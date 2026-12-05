# Roadmap

Status: **v0.2.0 shipped.** This file records what is proved today and what is
deliberately next. It replaces the original `PLAN.md`, whose "proposed, awaiting
go-ahead" header had gone stale the moment v0.1.0 was tagged.

## What is proved today

### v0.1.0 — the numeric core

* `ReinsuranceLean.Basic` — basis-point arithmetic (`applyBps`), `LossEvent`,
  the typed `TreatySubjectivity` boundary, `TreatyState`.
* `ReinsuranceLean.XoL` — excess-of-loss layers, reinstatement premium, towers,
  the hours clause.
* `ReinsuranceLean.QuotaShare` — quota-share cession, ceding commission,
  sliding-scale and step commission.
* Four headline invariants: aggregate capacity conservation
  (`xol_aggregate_cap_invariant`), loss conservation
  (`xol_loss_conservation`), zero-loss no-op (`xol_zero_loss_noop`) and bounded
  quota-share cession (`quota_share_bounded_cession`).

### v0.2.0 — the tower closes its own gap

v0.1.0 proved capacity conservation one layer at a time, but the example runs a
*tower*. v0.2.0 proves the tower-level statements:

| Theorem | Statement |
| --- | --- |
| `tower_aggregate_cap_invariant` | over any sequence of occurrences, tower cession + remaining shared capacity = `Σ limit * (1 + reinstatements)` |
| `tower_fold_ceded_le_ground_up` | cumulative cession never exceeds the sum of ground-up losses (well-formed tower) |
| `tower_fold_retained_add_ceded` | cumulative retained + cumulative ceded = sum of ground-up losses |
| `layerCeded_mono_loss` | a larger ground-up loss never lowers the cession at fixed capacity |

## Design decisions that are not up for renegotiation

These are what make the proofs cheap and the claims honest:

* **No Mathlib.** The arithmetic is linear integer arithmetic on `Nat`, which
  `omega` decides; a full build stays under a second.
* **Exact arithmetic only.** Currency is `Nat` minor units; rates are basis
  points over `10000`; no `Float` anywhere.
* **Floor rounding for ceded amounts**, documented, and the convention under
  which the monotonicity lemmas hold without side conditions.
* **The subjectivity boundary is typed.** Occurrence aggregation, legal reading,
  adjuster certification and layer allocation are `TreatySubjectivity` values
  answered from outside the kernel, never `axiom`s.

## Next, in order

1. **Per-risk XL with AAD and AAL.** The interesting theorem is a negative one:
   incremental recovery is order-dependent while the total is invariant. That is
   the formal justification for anti-bunching wording, and a reviewing actuary
   will look for it first.
2. **Stop loss in loss space**, not ratio space, so the compounding-rounding
   error that ratio-space formulations hide cannot occur.
3. **Profit commission with a carried-forward deficit**, proved not to increase
   a later payout.
4. **Follow-the-fortunes fragment**: recovery depends only on settled amounts.
5. **Per-layer reinstatement pools.** The current tower shares one pool across
   layers; real towers usually give each layer its own. This is a change to
   `towerStep` plus the corresponding invariants, not a new module.

## Non-goals

Treaty/obligatory forms, financial reinsurance, loss portfolio transfers, cat
bond triggers, IFRS 17 measurement, multi-year discounting, currency translation
and any stochastic model. The library is discrete and exact by design.

## How a change is accepted

1. `lake build` exits 0 with no warnings.
2. `grep -rn sorry ReinsuranceLean/` returns nothing, and no `axiom`, `admit`
   or `native_decide` appears in the sources.
3. `#print axioms` on every headline theorem reports only `propext` and
   `Quot.sound` (or nothing).
4. Every numeric claim in the README is either a `#eval` output or a
   kernel-checked `example`, so a definition change that breaks it fails the
   build.
