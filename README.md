# ReinsuranceLean

Formally verified reinsurance contract mechanics in Lean 4.

Reinsurance wording is full of arithmetic that everyone agrees on and nobody
tests: excess layers, reinstatement premiums, aggregate limits, hours clauses,
quota-share cessions. `ReinsuranceLean` models that arithmetic exactly — `Nat`
minor units, basis points, no floating point — and proves the properties an
actuary or auditor would want to assert about it, with the Lean 4 kernel as the
judge.

```lean
import ReinsuranceLean

open ReinsuranceLean ReinsuranceLean.Examples

-- $10,000,000 xs $5,000,000, 2 reinstatements at 100%
def layer : XoLLayer :=
  { name := "1st layer"
    retention := 5_000_000
    limit := 10_000_000
    reinstatements := 2
    reinstatementRateBps := 10000
    proRataTime := true }

#eval (runLayer layer [7_000_000, 12_000_000, 30_000_000]).totalCededPaid   -- 19000000
```

## Quickstart (under a minute)

Requires [elan](https://github.com/leanprover/elan), which installs the pinned
toolchain on first use. There are no dependencies and no Mathlib.

```console
$ git clone https://github.com/LAguilon/ReinsuranceLean.git
$ cd ReinsuranceLean
$ lake build
Build completed successfully (8 jobs).

$ lake env lean --stdin <<'EOF'
import ReinsuranceLean

open ReinsuranceLean ReinsuranceLean.Examples

-- The three-layer Property Cat tower, run over the hurricane season.
#eval (finalStateTower propertyCatTower hurricaneSeason).totalCededPaid
#eval (finalStateTower propertyCatTower hurricaneSeason).remainingAggregate
EOF
162000000
18000000
```

`162000000 + 18000000 = 180000000` is the tower's aggregate capacity, conserved
by `tower_aggregate_cap_invariant` (and checked numerically by a kernel `example`
in `ReinsuranceLean/Examples.lean`).

## Why this exists

Every reinsurance model in production is a spreadsheet or a pricing library that
*computes* a number. Almost none of them can *prove* that the number is
internally consistent — that the layer never paid more than its aggregate limit,
that ceded plus retained equals the ground-up loss, that a zero loss cost
nothing. Those are exactly the properties that fail silently after a refactor.

This library states them as Lean theorems and discharges them in the kernel.

## Design

### Exact arithmetic only

* Currency is `Nat`, in whatever minor unit the contract uses.
* Rates, shares and loss ratios are basis points: a `Nat` interpreted as parts
  per 10,000, so `10000` means 100%.
* There is **no `Float` anywhere in the library.** Every obligation is linear
  integer arithmetic, which is why `omega` closes essentially all of the proofs
  and why the results are exact rather than approximately right.

`applyBps` rounds *down*, the conservative convention for ceded amounts and the
one under which the monotonicity lemmas hold without side conditions.

### The typed subjectivity boundary

A contract is not only arithmetic. "Did these three windstorm reports form one
occurrence?" is a judgement delegated to an adjuster, a lawyer, or a clause
committee — not something a kernel can decide.

Rather than smuggling such judgements in as assumptions or `axiom`s, the library
makes them a **first-class typed value**:

```lean
inductive TreatySubjectivity where
  | occurrenceAggregation (eventIds : List Nat)
  | hoursClauseBoundary (windowHours : Nat) (anchorEventId : Nat)
  | legalInterpretation (question : String)
  | adjusterCertification (eventId : Nat)
  | allocationToLayer (eventId : Nat) (layerName : String)
```

`OracleAnswer` pairs a `TreatySubjectivity` question with the external answer.
The consequence is precise and auditable:

* The kernel proves everything that *follows from* a given answer.
* The kernel can never invent an answer. If a computation needs one, it appears
  as a required input in the type, not as a hidden default.

`LossEvent.isCertified` is the same idea in miniature: certification is data, and
the hours-clause aggregator filters on it rather than assuming it.

### Module layout

| Module | Contents |
| --- | --- |
| `ReinsuranceLean.Basic` | `applyBps`, `LossEvent`, `TreatySubjectivity`, `OracleAnswer`, `TreatyState` |
| `ReinsuranceLean.XoL` | `XoLLayer`, `layerCeded`, `reinstatementPremium`, `applyOccurrenceToLayer`, `towerStep` / `applyOccurrenceToTower`, `TowerDisjoint`, hours clause (`windowLoss`, `maxWindowLoss`) |
| `ReinsuranceLean.QuotaShare` | `QuotaShareTreaty`, `cedeLoss`, `cedePremium`, `cedingCommission`, `slidingScaleCommission`, `thresholdCommission` |
| `ReinsuranceLean.Proofs` | the verified invariants, layer- and tower-level |
| `ReinsuranceLean.Examples` | a 3-layer Property Cat tower and worked `#eval` runs |

### Excess of loss semantics

For one occurrence and one layer, three caps apply in order:

```
ceded = min ( min (loss - retention) limit ) remainingAggregate
```

so a layer pays the excess over its attachment point, never more than its
per-occurrence limit, and never more than the aggregate capacity it has left.
Aggregate capacity starts at `limit * (1 + reinstatements)`.

Reinstatement premium is charged **pro rata as to amount**:
`applyBps ceded reinstatementRateBps`, and only when the layer actually has
reinstatements to consume. `proRataTime` is recorded on the layer but not
modelled — time proration depends on the policy period, which is a
`TreatySubjectivity` input.

Towers walk a loss down a `List XoLLayer` against one shared aggregate pool.
`TowerDisjoint` states the well-formedness condition (each layer attaches at or
above the top of the one below) and `towerDisjointCheck` decides it at runtime.

## Verified invariants

All five headline theorems, plus the companions, are closed by the kernel. Their
`#print axioms` output is `[propext, Quot.sound]` or `[propext]` — no `sorryAx`,
no `Classical.choice`, no custom axioms.

### 1. `xol_aggregate_cap_invariant`

```lean
theorem xol_aggregate_cap_invariant (layer : XoLLayer) (losses : List Nat) :
    let finalState :=
      losses.foldl (fun st loss => applyOccurrenceToLayer layer st loss) (initialState layer)
    finalState.totalCededPaid + finalState.remainingAggregate
      = layer.limit * (1 + layer.reinstatements)
```

For **any** sequence of ground-up losses, paid plus remaining equals total
aggregate capacity. Nothing is created and nothing leaks: a layer can pay at most
one limit per reinstatement purchased, and every unit paid consumes exactly one
unit of capacity. Proved by induction over the loss list
(`fold_preserves_capacity` is the inductive engine).

### 2. `xol_loss_conservation`

```lean
theorem xol_loss_conservation (layer : XoLLayer) (st : TreatyState) (loss : Nat) :
    ((applyOccurrenceToLayer layer st loss).totalRetainedByCedent - st.totalRetainedByCedent)
        + ((applyOccurrenceToLayer layer st loss).totalCededPaid - st.totalCededPaid)
      = loss
```

For every loss event, `cedentRetained + reinsurerPayout = groundUpLoss`. Stated on
the *increments* of `TreatyState` so it composes: apply it once per event and the
book stays balanced. The event-level form is also provided as
`xol_loss_conservation_iff`, and the book-level corollary
`xol_retained_add_ceded` shows retained + ceded over a whole sequence equals the
sum of ground-up losses.

### 3. `xol_zero_loss_noop`

```lean
theorem xol_zero_loss_noop (layer : XoLLayer) (st : TreatyState) :
    applyOccurrenceToLayer layer st 0 = st
```

A `0` loss leaves `TreatyState` completely unchanged, and therefore incurs `0`
reinstatement premium (see `xol_zero_loss_no_premium`). Full state equality, not
just field-by-field.

### 4. `quota_share_bounded_cession`

```lean
theorem quota_share_bounded_cession (t : QuotaShareTreaty) (loss : Nat)
    (h : t.cessionBps ≤ 10000) : cedeLoss t loss ≤ loss
```

When `cessionBps ≤ 10000`, ceded loss never exceeds the ground-up loss — with or
without a per-occurrence cap. Companions: `quota_share_loss_conservation`
(retained + ceded = loss) and `quota_share_premium_bounded`.

### 5. `tower_aggregate_cap_invariant`

```lean
theorem tower_aggregate_cap_invariant (layers : List XoLLayer) (losses : List Nat) :
    let finalState :=
      losses.foldl (fun st l => (applyOccurrenceToTower layers st l).1) (initialStateTower layers)
    finalState.totalCededPaid + finalState.remainingAggregate
      = (layers.map aggregateCapacity).sum
```

The tower-level analogue of Invariant 1. Invariant 1 covers one layer; this one
covers the object the example actually runs. Across **any** sequence of
occurrences, the tower's cumulative cession plus the shared capacity still
standing equals the pool it started with, `Σ limit * (1 + reinstatements)`.
The inductive engine is `towerStep_capacity_add_ceded` (`capacity + ceded = cap`
for one step) fed through `tower_fold_preserves_capacity`.

Companions, all for a well-formed (`TowerDisjoint`) tower:

| Theorem | Statement |
| --- | --- |
| `tower_fold_ceded_le_ground_up` | cumulative cession never exceeds the sum of ground-up losses |
| `tower_fold_retained_add_ceded` | cumulative retained + cumulative ceded = sum of ground-up losses |
| `tower_occurrence_ceded_le_loss` | one occurrence's cession never exceeds that occurrence's loss |
| `layerCeded_mono_loss` | a larger ground-up loss never lowers the cession at fixed capacity |

### Tower and commission results

| Theorem | Statement |
| --- | --- |
| `towerStep_ceded_le_capacity` | a tower never cedes more than the capacity pool it started with |
| `towerStep_capacity_le` | a tower never increases the capacity pool |
| `towerStep_capacity_add_ceded` | one tower step consumes exactly the capacity it cedes |
| `towerStep_ceded_le_of_disjoint` | for a `TowerDisjoint` tower, cession for one occurrence never exceeds the loss |
| `tower_loss_conservation` | for a `TowerDisjoint` tower, retained + ceded = ground-up loss |
| `slidingScaleCommission_monotone` | a better cedent margin never lowers the sliding-scale commission |
| `slidingScaleCommission_bounds` | the scale stays within `[minBps, maxBps]` |
| `thresholdCommission_antitone` | the step scale never increases as the loss ratio worsens |

## Example: a three-layer Property Cat tower

`ReinsuranceLean/Examples.lean` models

| Layer | Terms | Reinstatements |
| --- | --- | --- |
| 1 | $10M xs $5M | 2 @ 100% |
| 2 | $25M xs $15M | 1 @ 50% |
| 3 | $50M xs $40M | 1 @ 100% |

Aggregate capacity 180,000,000. Five certified windstorm events (plus one
uncertified) run through it:

```
(id, groundUpLoss, ceded, remainingAggregate, premiumPaid)
(1,   3_000_000,         0, 180_000_000,          0)
(2,  12_000_000,  7_000_000, 173_000_000,   7_000_000)
(3,  20_000_000, 15_000_000, 158_000_000,  19_500_000)
(4,  60_000_000, 55_000_000, 103_000_000,  62_000_000)
(5, 100_000_000, 85_000_000,  18_000_000, 134_500_000)
(6,   1_000_000,         0,  18_000_000, 134_500_000)
```

`162_000_000 + 18_000_000 = 180_000_000`: Invariant 1 holds on the tower,
numerically and by proof. Event 1 sits below the attachment point and cedes
nothing; event 6 is uncertified and excluded by the hours-clause aggregator.

The hours clause picks up the three Hurricane Alpha reports at hours 0, 18 and 30
inside a 72-hour window: `windowLoss ... 0 72 = 35_000_000`.

## Build

```console
$ lake build
```

No dependencies. No Mathlib. Lean toolchain is pinned by `lean-toolchain`
(`leanprover/lean4:v4.35.0`); install it with
[elan](https://github.com/leanprover/elan).

To check that nothing has been papered over:

```console
$ grep -rn "sorry" ReinsuranceLean/
$ lake env lean --run /dev/stdin <<< 'import ReinsuranceLean
#print axioms ReinsuranceLean.xol_aggregate_cap_invariant'
```

## Use as a dependency

Add the package to your `lakefile.toml`:

```toml
[[require]]
name = "ReinsuranceLean"
git = "https://github.com/LAguilon/ReinsuranceLean"
rev = "v0.2.0"
```

or, for a local checkout:

```toml
[[require]]
name = "ReinsuranceLean"
path = "../ReinsuranceLean"
```

Then `import ReinsuranceLean` and `open ReinsuranceLean`.

## CI

`.github/workflows/lean_action_ci.yml` builds the library on every push and pull
request with `leanprover/lean-action@v1`, and fails the job if any `sorry`,
`axiom`, `admit` or `native_decide` appears in the sources.

## Scope and limitations

This library models contract *mechanics*, not pricing, reserving or capital. In
particular:

* The tower model shares one aggregate capacity pool across all layers. Real
  towers usually give each layer its own reinstatement structure; that refinement
  is a straightforward change to `towerStep` but is not what is proved here.
* Reinstatements are pro rata as to amount only. `proRataTime` is recorded and
  documented, not applied.
* The hours clause takes the conservative reading (the worst anchor). A certified
  aggregation decision should be supplied as an `OracleAnswer`.
* `TreatyState` is a running ledger, not a full contract representation: there is
  no premium ledger, no cash-flow timing and no discounting.
* Nothing here is actuarial, legal or tax advice.

## Roadmap

See [ROADMAP.md](ROADMAP.md) for what is proved today, the design decisions that
are fixed, and the next increments (per-risk XL with AAD/AAL, stop loss in loss
space, profit commission, follow-the-fortunes, per-layer reinstatement pools).

## License

Apache-2.0. See [LICENSE](LICENSE).
