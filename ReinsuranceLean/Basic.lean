/-
  ReinsuranceLean.Basic

  Primitive vocabulary for exact-arithmetic reinsurance contract mechanics.

  Design commitments (see README):

  * Currency is `Nat` in the contract's minor unit. There is no floating-point
    arithmetic anywhere in the library, so every downstream obligation is
    decidable integer arithmetic that `omega` can discharge.
  * Rates, shares and loss ratios are basis points: a `Nat` interpreted as
    "parts per 10,000", so `10000` denotes 100%.
  * Every judgement that is *not* an arithmetic consequence of the contract
    wording -- occurrence aggregation, legal reading, adjuster certification --
    is modelled explicitly as a `TreatySubjectivity` value that must be supplied
    from outside the kernel. The library never guesses these.
-/
namespace ReinsuranceLean

/-! ## Basis points -/

/-- Basis-point denominator. `10000` bps == 100%. -/
abbrev BPS_TOTAL : Nat := 10000

/-- Apply `bps` basis points to `amount`, rounding **down** to the minor unit.

`applyBps 1_000_000 2500 = 250_000`, i.e. 25% of one million.

Rounding down is the conservative convention for ceded amounts and is the
convention under which the monotonicity and conservation lemmas below hold
without side conditions. -/
def applyBps (amount bps : Nat) : Nat := (amount * bps) / 10000

@[simp] theorem applyBps_zero_amount (bps : Nat) : applyBps 0 bps = 0 := by
  simp [applyBps]

@[simp] theorem applyBps_zero_rate (amount : Nat) : applyBps amount 0 = 0 := by
  simp [applyBps]

/-- `applyBps` is monotone in the amount. -/
theorem applyBps_mono {a b : Nat} (r : Nat) (h : a ≤ b) : applyBps a r ≤ applyBps b r := by
  unfold applyBps
  exact Nat.div_le_div_right (Nat.mul_le_mul_right r h)

/-- `applyBps` is monotone in the rate. -/
theorem applyBps_rate_mono (a : Nat) {r s : Nat} (h : r ≤ s) : applyBps a r ≤ applyBps a s := by
  unfold applyBps
  exact Nat.div_le_div_right (Nat.mul_le_mul_left a h)

/-- A rate of at most 100% never cedes more than the whole. -/
theorem applyBps_le_self {a r : Nat} (h : r ≤ 10000) : applyBps a r ≤ a := by
  unfold applyBps
  have hmul : a * r ≤ a * 10000 := Nat.mul_le_mul_left a h
  calc a * r / 10000 ≤ a * 10000 / 10000 := Nat.div_le_div_right hmul
    _ = a := Nat.mul_div_left a (by decide : 0 < 10000)

/-- A rate of 100% cedes the whole amount exactly. -/
theorem applyBps_full (a : Nat) : applyBps a 10000 = a := by
  unfold applyBps
  exact Nat.mul_div_left a (by decide : 0 < 10000)

/-- Rates above 100% are outside the contract vocabulary. -/
theorem applyBps_eq_zero_of_zero {a r : Nat} (h : a = 0) : applyBps a r = 0 := by
  subst h; simp

/-! ## Loss events -/

/-- A single reported loss event.

`isCertified` records whether an adjuster has certified the ground-up loss.
Certification is *external* to the contract arithmetic, so the library treats it
as data rather than deriving it. -/
structure LossEvent where
  /-- Stable identifier, used by the hours clause to refer to an anchor event. -/
  id : Nat
  /-- Hours since the treaty's epoch. Discrete, so window arithmetic is exact. -/
  timestampHours : Nat
  /-- Peril code, e.g. `"WINDSTORM"`. Free-form; never used in arithmetic. -/
  peril : String
  /-- Ground-up loss in minor units, before any treaty application. -/
  groundUpLoss : Nat
  /-- Whether the loss has been certified by an appointed adjuster. -/
  isCertified : Bool
  deriving Repr, DecidableEq

/-! ## The typed subjectivity boundary

These are the questions a reinsurance contract delegates to people: did the
events form one occurrence, what does the clause mean, has the loss been
certified, how is a recovery allocated across the tower. Encoding them as an
`inductive` makes the boundary explicit and machine-checkable: the kernel can
prove what follows *given* an answer, and can never silently invent one. -/

/-- An open question that the contract text delegates to an external party. -/
inductive TreatySubjectivity where
  /-- Hours clause: which reported events aggregate into one occurrence. -/
  | occurrenceAggregation (eventIds : List Nat)
  /-- Hours clause: the window length and the anchor event that starts it. -/
  | hoursClauseBoundary (windowHours : Nat) (anchorEventId : Nat)
  /-- Legal reading of ambiguous wording. -/
  | legalInterpretation (question : String)
  /-- Adjuster certification of a reported loss. -/
  | adjusterCertification (eventId : Nat)
  /-- Allocation of a single recovery across competing layers. -/
  | allocationToLayer (eventId : Nat) (layerName : String)
  deriving Repr, DecidableEq

/-- A `TreatySubjectivity` question together with the external answer. This is
the only channel through which non-arithmetic facts enter a computation. -/
structure OracleAnswer where
  boundary : TreatySubjectivity
  answer : String
  deriving Repr, DecidableEq

/-! ## Treaty state -/

/-- Running state of a treaty. All four fields are monotone-by-construction
except `remainingAggregate`, which only ever decreases.

The invariant proved in `ReinsuranceLean.Proofs` is

  `totalCededPaid + remainingAggregate = limit * (1 + reinstatements)`.

i.e. the aggregate capacity of the layer is conserved: every unit of limit paid
out is one unit of aggregate capacity consumed. -/
structure TreatyState where
  /-- Aggregate capacity still available to pay losses, in minor units. -/
  remainingAggregate : Nat
  /-- Cumulative amount the reinsurer has paid. -/
  totalCededPaid : Nat
  /-- Cumulative amount the cedent has borne itself. -/
  totalRetainedByCedent : Nat
  /-- Cumulative reinstatement premium the cedent has paid. -/
  reinstatementPremiumPaid : Nat
  deriving Repr, DecidableEq

/-- The zero state. Not usually the right starting point for an XoL layer --
use `ReinsuranceLean.XoL.initialState`, which seeds the aggregate capacity. -/
def TreatyState.empty : TreatyState :=
  { remainingAggregate := 0
    totalCededPaid := 0
    totalRetainedByCedent := 0
    reinstatementPremiumPaid := 0 }

@[simp] theorem TreatyState.empty_remaining : TreatyState.empty.remainingAggregate = 0 := rfl
@[simp] theorem TreatyState.empty_ceded : TreatyState.empty.totalCededPaid = 0 := rfl

end ReinsuranceLean
