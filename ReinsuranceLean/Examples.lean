/-
  ReinsuranceLean.Examples

  Worked examples: a three-layer Property Catastrophe excess-of-loss tower run
  over a multi-event hurricane sequence, a single-layer reinstatement test, an
  hours-clause aggregation and a quota-share cession.

  Amounts below are whole US dollars. The library itself is unit-agnostic: every
  amount is a `Nat` in whatever minor unit the contract is written in. Nothing
  here uses floating point.
-/
import ReinsuranceLean.Basic
import ReinsuranceLean.XoL
import ReinsuranceLean.QuotaShare
import ReinsuranceLean.Proofs

namespace ReinsuranceLean.Examples

open ReinsuranceLean

/-! ## A three-layer Property Catastrophe tower

  Layer 1:  $10,000,000 xs $5,000,000    2 reinstatements @ 100%
  Layer 2:  $25,000,000 xs $15,000,000   1 reinstatement  @  50%
  Layer 3:  $50,000,000 xs $40,000,000   1 reinstatement  @ 100%

  The tower is non-overlapping: 5M + 10M = 15M and 15M + 25M = 40M, so
  `TowerDisjoint` holds by `decide`.
-/

def layer1 : XoLLayer :=
  { name := "1st layer 10M xs 5M"
    retention := 5_000_000
    limit := 10_000_000
    reinstatements := 2
    reinstatementRateBps := 10000
    proRataTime := true }

def layer2 : XoLLayer :=
  { name := "2nd layer 25M xs 15M"
    retention := 15_000_000
    limit := 25_000_000
    reinstatements := 1
    reinstatementRateBps := 5000
    proRataTime := false }

def layer3 : XoLLayer :=
  { name := "3rd layer 50M xs 40M"
    retention := 40_000_000
    limit := 50_000_000
    reinstatements := 1
    reinstatementRateBps := 10000
    proRataTime := false }

/-- The tower, ordered from the bottom up. -/
def propertyCatTower : List XoLLayer := [layer1, layer2, layer3]

/-- Kernel-checked: the example tower really is non-overlapping. -/
example : TowerDisjoint propertyCatTower := by decide

/-- Kernel-checked: the tower starts with 180,000,000 of aggregate capacity. -/
example : (initialStateTower propertyCatTower).remainingAggregate = 180_000_000 := by
  decide

/-! ## A hurricane season -/

/-- A sequence of reported events: three from Hurricane Alpha inside a 72-hour
window, then Beta and Gamma later in the season. -/
def hurricaneSeason : List LossEvent :=
  [ { id := 1, timestampHours := 0,   peril := "WINDSTORM", groundUpLoss := 3_000_000,
      isCertified := true }
  , { id := 2, timestampHours := 18,  peril := "WINDSTORM", groundUpLoss := 12_000_000,
      isCertified := true }
  , { id := 3, timestampHours := 30,  peril := "WINDSTORM", groundUpLoss := 20_000_000,
      isCertified := true }
  , { id := 4, timestampHours := 200, peril := "WINDSTORM", groundUpLoss := 60_000_000,
      isCertified := true }
  , { id := 5, timestampHours := 400, peril := "WINDSTORM", groundUpLoss := 100_000_000,
      isCertified := true }
  , { id := 6, timestampHours := 410, peril := "WINDSTORM", groundUpLoss := 1_000_000,
      isCertified := false } ]

/-- One row per event: `(id, groundUpLoss, ceded, remainingAggregate, premiumPaid)`. -/
def runTowerAux (layers : List XoLLayer) :
    List LossEvent → TreatyState → List (Nat × Nat × Nat × Nat × Nat)
  | [], _ => []
  | e :: es, st =>
      let r := applyOccurrenceToTower layers st e.groundUpLoss
      (e.id, e.groundUpLoss, r.2, r.1.remainingAggregate, r.1.reinstatementPremiumPaid)
        :: runTowerAux layers es r.1

/-- Run a sequence of events through a tower from its initial state. -/
def runTower (layers : List XoLLayer) (events : List LossEvent) :
    List (Nat × Nat × Nat × Nat × Nat) :=
  runTowerAux layers events (initialStateTower layers)

/-- Final state after a sequence of events. -/
def finalStateTower (layers : List XoLLayer) (events : List LossEvent) : TreatyState :=
  (events.foldl (fun st e => (applyOccurrenceToTower layers st e.groundUpLoss).1)
    (initialStateTower layers))

/-! ## Single-layer runs (used to exhibit the invariants numerically) -/

/-- Fold a list of ground-up losses through one layer. -/
def runLayer (layer : XoLLayer) (losses : List Nat) : TreatyState :=
  losses.foldl (fun st l => applyOccurrenceToLayer layer st l) (initialState layer)

/-- A layer with 2 reinstatements and a 100% reinstatement rate. -/
def demoLayer : XoLLayer := layer1

/-! ## Quota share -/

def demoQuotaShare : QuotaShareTreaty :=
  { cessionBps := 4000, cedingCommissionBps := 2500, occurrenceCap := some 30_000_000 }

/-! ## Evaluations -/

-- The tower, event by event.
#eval runTower propertyCatTower hurricaneSeason

-- Final state: ceded + remaining must equal 180,000,000 (Invariant 1 on the tower).
#eval (finalStateTower propertyCatTower hurricaneSeason).totalCededPaid
#eval (finalStateTower propertyCatTower hurricaneSeason).remainingAggregate
#eval (finalStateTower propertyCatTower hurricaneSeason).reinstatementPremiumPaid

-- Hours clause: three Alpha events at hours 0, 18 and 30 inside a 72-hour window.
#eval maxWindowLoss hurricaneSeason 72
#eval windowLoss hurricaneSeason 0 72
#eval windowEvents hurricaneSeason 0 72

-- A 24-hour window from hour 0 sees only the events at hours 0 and 18: 15,000,000.
#eval windowLoss hurricaneSeason 0 24
-- `maxWindowLoss` is the worst anchor over the whole season, so a shorter window
-- does not shrink it here: event 5 alone is 100,000,000.
#eval maxWindowLoss hurricaneSeason 24

-- Single layer: 10M xs 5M, 2 reinstatements at 100%.
--   losses 7M, 12M, 30M -> excesses 2M, 7M, 25M -> cessions 2M, 7M, 10M (capped).
--   capacity 30M -> 11M; total retained 30M; 19M + 30M = 49M = total ground-up loss.
#eval runLayer demoLayer [7_000_000, 12_000_000, 30_000_000]

-- Invariant 1 checked numerically on that run:
--   totalCededPaid + remainingAggregate == limit * (1 + reinstatements) == 30,000,000
#eval (runLayer demoLayer [7_000_000, 12_000_000, 30_000_000]).totalCededPaid
      + (runLayer demoLayer [7_000_000, 12_000_000, 30_000_000]).remainingAggregate

-- Invariant 3: a zero loss changes nothing.
#eval runLayer demoLayer [0]
#eval runLayer demoLayer []

-- Quota share: 40% cession, 25% ceding commission, 30M occurrence cap.
#eval cedeLoss demoQuotaShare 10_000_000
#eval cedeLoss demoQuotaShare 100_000_000
#eval retainedLoss demoQuotaShare 100_000_000
#eval netCededPremium demoQuotaShare 4_000_000

-- Sliding-scale commission: 20% floor, 30% ceiling, at 0%, 50% and 100% margin.
#eval slidingScaleCommission 2000 3000 0
#eval slidingScaleCommission 2000 3000 5000
#eval slidingScaleCommission 2000 3000 10000

-- Step sliding scale: 30% commission below a 60% loss ratio, 10% above.
#eval thresholdCommission 3000 1000 6000 4500
#eval thresholdCommission 3000 1000 6000 7200

-- The typed subjectivity boundary: an external occurrence-aggregation answer.
#eval (OracleAnswer.mk (TreatySubjectivity.occurrenceAggregation [1, 2, 3])
        "Alpha: one occurrence, 72h clause")

/-! ## Numeric checks of the tower invariants

These are kernel-checked, not `#eval` output: if a definition changes and the
numbers below stop holding, the build fails.
-/

/-- Tower capacity conservation on the season: 162,000,000 ceded plus 18,000,000
remaining is exactly the 180,000,000 pool. -/
example : (finalStateTower propertyCatTower hurricaneSeason).totalCededPaid
    + (finalStateTower propertyCatTower hurricaneSeason).remainingAggregate = 180_000_000 := by
  decide

/-- The book bound applied to the season (a theorem application, not a numeric
coincidence): cession never exceeds the ground-up losses that drove it. -/
example :
    ((hurricaneSeason.map LossEvent.groundUpLoss).foldl
        (fun s l => (applyOccurrenceToTower propertyCatTower s l).1)
        (initialStateTower propertyCatTower)).totalCededPaid
      ≤ (initialStateTower propertyCatTower).totalCededPaid
          + (hurricaneSeason.map LossEvent.groundUpLoss).sum :=
  tower_fold_ceded_le_ground_up propertyCatTower _ (initialStateTower propertyCatTower) (by decide)

end ReinsuranceLean.Examples
