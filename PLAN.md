# Plan — Lean 4 verification of standard facultative reinsurance contracts

Status: proposed, awaiting go-ahead on scope.
Target: `v0.1.0` — a Mathlib-free Lean 4 library where every contract payout rule is a
total function on exact integers, every invariant is a kernel-checked theorem, and
`grep` for `sorry` returns nothing.

---

## 0. Verified environment (measured, not assumed)

| Item | Value | Evidence |
|---|---|---|
| Lean | `4.35.0`, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` | `lean --version` |
| Lake | `5.0.0-src+eb6cafb` | `lake --version` |
| Toolchain | `leanprover/lean4:v4.35.0` installed via elan into `~/.elan` | `ls ~/.elan/toolchains` |
| Mathlib | **absent, and deliberately not added** | see §1 |
| Compile speed | 1.3 s for a 60-line module incl. `omega`, `simp`, `#eval` | timing run |

A feasibility file with the exact numeric core of this plan (clamp, XL recovery,
pro-rata cession, list aggregation) compiles clean; it is checked in as
`docs/feasibility-smoke.lean`. It becomes `ReinsuranceLean/Basic/Clamp.lean` in Phase 1,
so Phase 1 starts from known-green code rather than from a template.

A partial skeleton already exists in the repository and **builds green** as of this commit:
`ReinsuranceLean/Basic.lean` (basis-point `applyBps`, `LossEvent`, `TreatySubjectivity`,
`TreatyState`) plus `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` and a Lean
GitHub Action. This plan adopts that vocabulary rather than replacing it — see D6.

Consequence for tactics: `omega`, `simp`, `decide`, `rfl`, `induction`, `rw` are available.
`linarith`, `nlinarith`, `ring`, `Finset`, `field_simp` are **not**. The plan is written
around that constraint instead of fighting it — see Risk R1.

---

## 1. Design decisions taken before any proof is attempted

**D1 — No Mathlib.** Rationale: (a) builds stay at ~2 s instead of ~4 min, so the
"compile after every file" rule from `AGENTS.md` is actually enforceable; (b) the
arithmetic is linear integer arithmetic on `Nat`, which `omega` already decides;
(c) an insurance library that depends on a 2 GB dependency tree is harder to audit and
harder for a reviewer to reproduce. Cost: no `Finset`, no `linarith`. Mitigation: a
hand-rolled `List`-based aggregation layer (~150 lines) with its own partition lemmas.

**D2 — `abbrev` over `structure` for units.** `abbrev Minor := Nat`, `abbrev Bps := Nat`,
with validity as a predicate (`Bps.Valid b := b ≤ 10000`) rather than a refinement type.
A wrapper structure would give type safety but forces `simp`/`omega` through coercions on
every goal. Type discipline is enforced at the *contract* boundary by `Terms.WF`, which is
where it pays for itself. Documented in `Basic/Units.lean` so the tradeoff is visible.

**D3 — Every rounding site is named and proved in both directions.** All divisions are
floor divisions on `Nat`. Each one gets a `*_floor_le` (upper bound) and, where it exists,
a matching lower bound `le_*_floor`, so no theorem silently hides a 1-unit leak. This is
the single most common way formalized actuarial code lies to its reader.

**D4 — Order dependence is a first-class result, not an inconvenience.** Aggregate
deductibles make *incremental* recoveries order-dependent even when the *total* is not.
The library will carry both: a total-recovery order-invariance theorem, and an explicit
`#eval` showing the incremental sequence differs. Anything that is genuinely
order-dependent is stated as such.

**D6 — Build on the existing skeleton, do not re-cut it.** `Basic.lean` already fixes the
vocabulary: `BPS_TOTAL`, `applyBps`, `LossEvent`, `TreatySubjectivity`, `TreatyState`, and
the conservation invariant `totalCededPaid + remainingAggregate = limit * (1 + reinstatements)`.
It also names two modules that do not exist yet — `ReinsuranceLean.XoL` and
`ReinsuranceLean.Proofs` — so those names are commitments, not suggestions. The plan below
fills them rather than inventing a parallel naming scheme. Where this document says
`cededLoss`, read it as a contract-level wrapper over `applyBps`.

**D5 — Contract payout depends only on reported paid loss.** "Follow the fortunes" as
market practice includes discretion and good faith, which are not formalizable. The
library formalizes the fragment that *is*: the payout functional's domain is
`(paidLoss, terms)` only, plus the monotonicity and no-re-underwriting consequences.
This limit is stated in the README rather than papered over.

---

## 2. Scope — which contracts count as "main standard facultative"

Ranked by market prevalence and by how much of the maths they exercise. All four are
in scope for `v0.1.0`; anything below the line is explicitly out.

| # | Contract | Core mechanic | Why it is in scope |
|---|---|---|---|
| F1 | **Facultative pro rata (quota share certificate)** | cession % of premium and loss, ceding commission | the base case every other form is compared against; exercises bps and floor rounding |
| F2 | **Facultative excess of loss, per risk** | attachment, limit, AAD, AAL, reinstatements | the numerically hardest; carries the split/aggregation hazards |
| F3 | **Facultative catastrophe XL** | event definition, hours clause, event limit, reinstatement | exercises aggregation over partitions and boundary conventions |
| F4 | **Facultative stop loss (aggregate XL on loss ratio)** | attachment/detachment loss ratio, annual aggregate | exercises ratio-vs-amount formulation, the classic rounding trap |

Supporting clauses modelled as separable modules, attachable to F1–F4:
ceding commission (F1), profit commission with carry-forward deficit, reinstatement
premium (amount and time pro rata), hours clause (F3), follow-the-fortunes fragment,
claims notification/aggregation rules.

Out of scope for `v0.1.0`: treaty/obligatory forms, financial reinsurance, loss
portfolio transfers, cat bond triggers, IFRS 17 measurement, multi-year discounting,
currency translation, any stochastic model. Also out: anything requiring real analysis —
this is a discrete, exact-arithmetic library by design.

---

## 3. Repository layout

`[exists]` marks files already in the repository; `[in flight]` marks a module being written
in a parallel workstream at the time of writing; everything else is new. `XoL.lean` already
defines `XoLLayer`, the hours-clause window functions and `aggregateUnderHoursClause`, and
compiles green — Phase 3 therefore *extends* it rather than creating it, and the AAD/AAL
and reinstatement work lands on top of the layer structure that is already there.

```
lakefile.toml                     [exists] no dependencies
lean-toolchain                    [exists] leanprover/lean4:v4.35.0
ReinsuranceLean.lean              [exists] root module
ReinsuranceLean/
  Basic.lean                      [exists] BPS_TOTAL, applyBps, LossEvent, TreatySubjectivity, TreatyState
  Basic/Clamp.lean                [new]    clamp, satSub, bounds/monotonicity lemmas
  Basic/Div.lean                  [new]    floor division calculus, superadditivity
  Basic/Agg.lean                  [new]    totalLoss, running fold, partition lemmas
  Terms.lean                      [new]    Terms record + WF predicate
  ProRata.lean                    [new]    F1
  XoL.lean                        [in flight] F2, incl. initialState (name already promised by Basic.lean)
  CatXL.lean                      [new]    F3
  StopLoss.lean                   [new]    F4
  Reinstatement.lean              [new]    amount + time pro rata
  HoursClause.lean                [new]    event windows, boundary convention
  Commission.lean                 [new]    ceding + profit commission, deficit carry-forward
  FollowFortunes.lean             [new]    payout-dependence fragment
  Proofs.lean                     [new]    conservation, no double count, limit integrity (name promised by Basic.lean)
Examples/Eval.lean                [new]    three worked certificates, exact output
scripts/verify.sh                 [new]    build + sorry audit + eval, single exit code
README.md                         [new]    clause → theorem map for a reviewing actuary
docs/feasibility-smoke.lean       [exists] green numeric core (Phase 1 seed)
```

`lakefile.toml` sets `-DwarningAsError=true` and `autoImplicit false`. A library that
compiles with warnings is a library with unresolved goals in disguise.

---

## 4. Phases

Each phase ends with `lake build` green, the audit script clean, and a commit. No phase
starts before the previous gate passes.

### Phase 0 — Skeleton and enforcement (≈0.5 h)
Toolchain, `lakefile.toml`, `.gitignore`, root module and CI already exist. Remaining work:
`scripts/verify.sh` (build, then fail on `sorry|admit|axiom|native_decide` outside
comments), `README.md` (referenced by `Basic.lean` and currently missing), and the empty
module files for the tree above with `import` edges wired so the graph is explicit before
it is filled.
**Gate:** `lake build` exits 0 on the skeleton; audit script proven to fail by temporarily
inserting a `sorry` in a scratch file (test the test).

### Phase 1 — Numeric core (≈2 h)
`clamp`, `satSub`, floor-division calculus, aggregation. `Minor`/`Bps`/`applyBps` are
already defined in `Basic.lean`; Phase 1 adds the missing lemmas around them rather than
redefining them, and promotes `clamp`/`xlRecovery` from the smoke file.

| Theorem | Statement |
|---|---|
| `clamp_le_hi` | `clamp x lo hi ≤ hi` |
| `le_clamp` | `lo ≤ x → x ≤ hi → clamp x lo hi = x` |
| `clamp_mono` | `a ≤ b → clamp a lo hi ≤ clamp b lo hi` |
| `clamp_of_hi_le_lo` | `hi ≤ lo → clamp x lo hi = hi` (degenerate terms) |
| `div_add_div_le` | `a / d + b / d ≤ (a + b) / d` (floor is superadditive) |
| `mul_div_le` | `d * (a / d) ≤ a` |
| `div_le_of_le_mul` | reuse core lemma, pin direction in docstring |

**Gate:** all green; `docs/feasibility-smoke.lean` folded in and deleted.

### Phase 2 — Terms and F1 pro rata (≈2 h)
`Terms` record (`cessionBps`, `commBps`, `att`, `lim`, `aad`, `aal`, `reinstCount`,
`reinstRateBps`, `hours`, `slAttBps`, `slDetBps`) + `WF`. Then cession functions.

| Theorem | Statement |
|---|---|
| `ceded_add_retained` | `cededLoss t l + retainedLoss t l = l` under `WF t` |
| `ceded_le_gross` | `cededLoss t l ≤ l` |
| `ceded_mono` | `l₁ ≤ l₂ → cededLoss t l₁ ≤ cededLoss t l₂` |
| `ceded_full` | `cessionBps = 10000 → cededLoss t l = l` |
| `commission_le_cededPremium` | `cedingCommission t p ≤ cededPremium t p` |
| `net_add_commission` | `netCededPremium + cedingCommission = cededPremium` |
| `proRata_split_le` | `cede a + cede b ≤ cede (a + b)` — splitting a loss cannot increase the cession |

### Phase 3 — F2 per-risk excess of loss (≈4 h, the hard phase)
Order: stateless per-claim recovery → AAD erosion fold → AAL → reinstatements.
`xlRecovery` is `clamp (loss - att) 0 lim` (already green in the smoke file).

| Theorem | Statement |
|---|---|
| `xl_le_limit` | per-claim recovery never exceeds the limit |
| `xl_mono` | monotone in gross loss |
| `xl_zero_below_att` | `loss ≤ att → recovery = 0` |
| `xl_capped_above` | `att + lim ≤ loss → recovery = lim` |
| `aad_total_invariant` | with AAD and AAL but no per-claim limit, `totalRecovery = min aal (totalLoss - att - aad)` — order-independent |
| `aad_incremental_order_dep` | explicit witness where two orderings give different incremental recoveries but the same total |
| `reinst_premium_le` | `RP ≤ cededPremium * rateBps / 10000` |
| `reinst_premium_mono` | RP monotone in recovery |
| `cumulative_le_capacity` | cumulative recovery `≤ lim * (1 + reinstCount)` |
| `xl_not_subadditive` | **honest negative result**: witness with `xl a + xl b > xl (a+b)` — per-risk XL rewards bunching, which is why anti-bunching wording exists |

The negative result is not decoration. It is the formal justification for a clause, and it
is the kind of thing a reviewing actuary will actually check first.

### Phase 4 — F3 catastrophe XL and hours clause (≈3 h)
Event model: `Claim := { at : Nat, amount : Nat }`; greedy 72 h windows from the first
unassigned claim. Convention fixed explicitly: window is `[start, start + hours)`.

| Theorem | Statement |
|---|---|
| `event_covers` | every claim lands in exactly one event |
| `event_disjoint` | distinct events have disjoint claim sets |
| `sum_events_eq_total` | sum of event totals equals total loss — no double count, no loss |
| `cat_le_eventLimit` | per-event recovery `≤` event limit |
| `cat_cumulative_le` | annual aggregate `≤` limit × (1 + reinstatements) |
| `hours_boundary` | a claim exactly at `start + hours` belongs to the *next* event (stated, proved, and documented as a convention, not a discovery) |

### Phase 5 — F4 stop loss (≈2 h)
Formulated in **loss space**, not ratio space:
`recovery = clamp (loss - attBps * premium / 10000) 0 ((detBps - attBps) * premium / 10000)`.
This kills the compounding-rounding error that ratio-space formulations hide, and makes
`omega` sufficient. Decision recorded in the module docstring.

| Theorem | Statement |
|---|---|
| `sl_le_limit` | `recovery ≤ (detBps - attBps) * premium / 10000` |
| `sl_mono` | monotone in loss |
| `sl_zero_below` / `sl_capped_above` | attachment and detachment behaviour |
| `sl_ratio_equiv` | on exact multiples of 10000, loss-space and ratio-space agree |

### Phase 6 — Commission clauses (≈2 h)
Ceding commission (already F1), profit commission with carried-forward deficit as a fold
over years.

| Theorem | Statement |
|---|---|
| `pc_nonneg` | profit commission `≥ 0` |
| `pc_le_cededPremium` | never exceeds the premium it is drawn from |
| `pc_antitone` | monotone decreasing in the year's loss |
| `deficit_never_increases_payout` | carrying a deficit forward cannot raise a later payout |

### Phase 7 — Follow-the-fortunes fragment (≈1.5 h)
`structure Settlement := { paid : Minor }`; payout total in `paid` and `Terms` only.

| Theorem | Statement |
|---|---|
| `ff_depends_only_on_paid` | two settlements with equal `paid` get equal recovery |
| `ff_no_reunderwriting` | recovery is invariant under any change to gross/expenses not reflected in `paid` |
| `ff_le_formula` | if the cedant settles at or below ground-up, recovery is `≤` the ground-up formula value |

### Phase 8 — Portfolio, examples, publication (≈2 h)
Aggregate over a `List` of contracts with pairwise-disjoint coverage; worked certificates
with exact `#eval` output; README with the clause→theorem map; tag `v0.1.0`.
**Gate:** full `verify.sh` green, `git tag -s` (or annotated if no signing key), push only
to a remote the user names — no remote is invented.

**Total: ≈19 h of focused work, roughly 3 working days. F2 is the critical path.**

---

## 5. Definition of done

1. `lake build` exits 0 with warnings-as-errors.
2. `scripts/verify.sh` exits 0; the `sorry` audit matches zero lines in `ReinsuranceLean/`.
3. `#print axioms` on every headline theorem reports only `propext`, `Classical.choice`,
   `Quot.sound` — or nothing.
4. `Examples/Eval.lean` prints the three worked certificates, and the numbers are
   reproduced by hand in the README so a reader can check them without Lean.
5. `docs/theorem-map.md` maps each contract clause to the theorem that constrains it, and
   lists what is *not* modelled.
6. Tag `v0.1.0` exists locally; remote push is a separate, user-authorized step.

---

## 6. Risks and pre-committed responses

| Risk | Why it bites | Response (decided now) |
|---|---|---|
| **R1** `omega` cannot handle multiplication of two variables | every rate application is `loss * bps`; a naive goal becomes nonlinear and unprovable | keep rates as *parameters* and prove monotonicity lemmas once per operator; never expand `loss * bps` into a nonlinear goal. Where a nonlinear fact is genuinely needed, prove it by `Nat.mul_le_mul` steps, not by tactic search |
| **R2** floor rounding silently weakens a theorem | a theorem that says `≤` when `=` is true is a lie of omission | D3: every division site carries upper *and* lower bounds, or a comment saying the lower bound does not exist |
| **R3** AAD/AAL make results order-dependent | incremental recovery is a function of claim sequence, not claim set | prove the total-invariance theorem, and exhibit the incremental counterexample; never state a per-claim theorem that presumes order independence |
| **R4** hours-clause boundary is a convention, not a fact | 72 h exactly is genuinely ambiguous in the market | fix `[start, start+hours)`, prove the consequence, label it a convention in the README |
| **R5** Mathlib-free aggregation is labour | partition and sum lemmas must be hand-proved | `Basic/Agg.lean` is scoped first in Phase 1, before any contract work, so the cost is paid once |
| **R6** scope creep into treaty forms | treaty wording is where the interesting maths actually lives | hard boundary at §2; treaty work is a separate `v0.2.0` decision |
| **R7** publishing blocked | no GitHub remote is configured in this workspace yet | Phase 8 gate reports the blocker rather than inventing a URL or tag |

---

## 7. Immediate next actions

1. Approve or amend the scope in §2 (in particular: is F4 stop loss wanted in `v0.1.0`,
   or should it slip to `v0.1.1`?).
2. Phase 0 commit: `scripts/verify.sh`, `README.md`, empty module files with wired imports.
3. Phase 1 commit: `Basic/Clamp.lean` promoted from the green smoke file, plus `Basic/Div.lean`
   and the lemmas `Basic.lean` leaves open (`applyBps_split_le`, rounding bounds).
