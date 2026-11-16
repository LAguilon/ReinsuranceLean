/-
  ReinsuranceLean.QuotaShare

  Quota-share treaties: proportional cession of loss and premium, a ceding
  commission, and a monotone sliding-scale commission structure.
-/
import ReinsuranceLean.Basic

namespace ReinsuranceLean

/-! ## Treaty -/

/-- A quota-share treaty: the reinsurer takes a fixed percentage of every loss
and every premium, returns a fixed percentage of ceded premium as commission,
and may apply a per-occurrence cap to its cession. -/
structure QuotaShareTreaty where
  /-- Share ceded, in basis points. `2500` = 25%. -/
  cessionBps : Nat
  /-- Ceding commission on ceded premium, in basis points. -/
  cedingCommissionBps : Nat
  /-- Optional per-occurrence cap on the ceded loss, in minor units. -/
  occurrenceCap : Option Nat
  deriving Repr, DecidableEq

/-! ## Cession -/

/-- Loss ceded for one occurrence: the quota share of the loss, clipped by the
optional per-occurrence cap. -/
def cedeLoss (t : QuotaShareTreaty) (loss : Nat) : Nat :=
  match t.occurrenceCap with
  | some cap => min (applyBps loss t.cessionBps) cap
  | none => applyBps loss t.cessionBps

/-- Loss retained by the cedent for one occurrence. -/
def retainedLoss (t : QuotaShareTreaty) (loss : Nat) : Nat :=
  loss - cedeLoss t loss

/-- Premium ceded: the quota share of the gross premium. -/
def cedePremium (t : QuotaShareTreaty) (premium : Nat) : Nat :=
  applyBps premium t.cessionBps

/-- Ceding commission the reinsurer returns to the cedent. -/
def cedingCommission (t : QuotaShareTreaty) (cededPremium : Nat) : Nat :=
  applyBps cededPremium t.cedingCommissionBps

/-- Premium actually retained by the reinsurer after ceding commission. -/
def netCededPremium (t : QuotaShareTreaty) (premium : Nat) : Nat :=
  cedePremium t premium - cedingCommission t (cedePremium t premium)

/-- A crude loss ratio in basis points, used to drive a sliding-scale
commission. Returns `0` when no premium has been written, rather than dividing
by zero. -/
def lossRatioBps (losses premiums : Nat) : Nat :=
  if premiums = 0 then 0 else (losses * 10000) / premiums

/-! ## Sliding-scale commission -/

/-- Continuous sliding-scale ceding commission.

Commission moves from `minBps` at zero margin to `maxBps` at full margin, in
proportion to `marginBps` (a normalised retained-margin measure in basis points:
`0` = worst, `10000` = best). -/
def slidingScaleCommission (minBps maxBps marginBps : Nat) : Nat :=
  min maxBps (minBps + applyBps marginBps (maxBps - minBps))

/-- The sliding scale never pays more than the ceiling, and never less than the
floor (when the floor is below the ceiling). -/
theorem slidingScaleCommission_bounds {minBps maxBps marginBps : Nat} (hm : minBps ≤ maxBps) :
    minBps ≤ slidingScaleCommission minBps maxBps marginBps ∧
      slidingScaleCommission minBps maxBps marginBps ≤ maxBps := by
  unfold slidingScaleCommission
  refine ⟨?_, Nat.min_le_left _ _⟩
  exact Nat.le_min.mpr ⟨hm, Nat.le_add_right minBps _⟩

/-- A better cedent margin never lowers the sliding-scale commission: the scale
is monotone in `marginBps`. -/
theorem slidingScaleCommission_monotone (minBps maxBps : Nat) {a b : Nat} (hab : a ≤ b) :
    slidingScaleCommission minBps maxBps a ≤ slidingScaleCommission minBps maxBps b := by
  unfold slidingScaleCommission
  refine Nat.le_min.mpr ⟨?_, ?_⟩
  · exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_refl maxBps)
  · exact Nat.le_trans (Nat.min_le_right _ _)
      (Nat.add_le_add_left (applyBps_mono (maxBps - minBps) hab) minBps)

/-- Threshold ("step") sliding scale: full commission while the loss ratio stays
at or below `thresholdBps`, minimum commission above it. -/
def thresholdCommission (aboveBps belowBps thresholdBps lossRatioBps : Nat) : Nat :=
  if lossRatioBps ≤ thresholdBps then aboveBps else belowBps

/-- The step sliding scale is antitone in the loss ratio: a worse loss ratio
never increases the commission. -/
theorem thresholdCommission_antitone {above below threshold : Nat} (h : below ≤ above)
    {a b : Nat} (hab : a ≤ b) :
    thresholdCommission above below threshold b ≤ thresholdCommission above below threshold a := by
  unfold thresholdCommission
  by_cases hb : b ≤ threshold
  · have ha : a ≤ threshold := Nat.le_trans hab hb
    simp [hb, ha]
  · by_cases ha : a ≤ threshold
    · simp [hb, ha]
      exact h
    · simp [hb, ha]

end ReinsuranceLean
