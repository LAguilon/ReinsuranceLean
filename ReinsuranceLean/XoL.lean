/-
  ReinsuranceLean.XoL

  Excess-of-loss layers, towers and hours clauses.

  An XoL layer pays the part of a ground-up loss that exceeds `retention`, up to
  `limit` per occurrence, subject to a finite aggregate capacity of
  `limit * (1 + reinstatements)`. Reinstatement premium is charged pro rata as
  to amount on each ceded dollar, at `reinstatementRateBps`.
-/
import ReinsuranceLean.Basic

namespace ReinsuranceLean

/-! ## Layers -/

/-- A single excess-of-loss layer. -/
structure XoLLayer where
  /-- Human-readable layer name, e.g. `"1st layer"`. -/
  name : String
  /-- Attachment point in minor units: the cedent bears everything below this. -/
  retention : Nat
  /-- Per-occurrence limit in minor units. -/
  limit : Nat
  /-- Number of reinstatements purchased. `0` means a single shot. -/
  reinstatements : Nat
  /-- Reinstatement premium rate in basis points, applied pro rata as to amount. -/
  reinstatementRateBps : Nat
  /-- Whether reinstatements are also pro rata as to time (documented, not
  modelled: time-based proration depends on the policy period, which is a
  `TreatySubjectivity` input). -/
  proRataTime : Bool
  deriving Repr, DecidableEq

/-- Total aggregate capacity of a layer: the original limit plus one limit for
each reinstatement purchased. -/
def aggregateCapacity (layer : XoLLayer) : Nat :=
  layer.limit * (1 + layer.reinstatements)

/-- The state a layer starts in: full aggregate capacity, nothing paid. -/
def initialState (layer : XoLLayer) : TreatyState :=
  { remainingAggregate := aggregateCapacity layer
    totalCededPaid := 0
    totalRetainedByCedent := 0
    reinstatementPremiumPaid := 0 }

/-- The amount a layer cedes for one occurrence, given how much aggregate
capacity is left.

Three caps apply in order: the excess over retention, the per-occurrence limit,
and the remaining aggregate. -/
def layerCeded (layer : XoLLayer) (capacity loss : Nat) : Nat :=
  min (min (loss - layer.retention) layer.limit) capacity

/-- Reinstatement premium for ceding `ceded` minor units.

Pro rata as to amount: premium = `ceded * rate`. Charged only when the layer
actually has reinstatements to consume, so a single-shot layer pays nothing. -/
def reinstatementPremium (layer : XoLLayer) (ceded : Nat) : Nat :=
  if layer.reinstatements = 0 then 0 else applyBps ceded layer.reinstatementRateBps

/-- Apply one occurrence's ground-up loss to a single layer.

`totalRetainedByCedent` grows by the part of the loss the layer did not pay, so
that retained + ceded equals the ground-up loss for that event (see
`ReinsuranceLean.Proofs.xol_loss_conservation`). -/
def applyOccurrenceToLayer (layer : XoLLayer) (st : TreatyState) (loss : Nat) : TreatyState :=
  { remainingAggregate := st.remainingAggregate - layerCeded layer st.remainingAggregate loss
    totalCededPaid := st.totalCededPaid + layerCeded layer st.remainingAggregate loss
    totalRetainedByCedent :=
      st.totalRetainedByCedent + (loss - layerCeded layer st.remainingAggregate loss)
    reinstatementPremiumPaid :=
      st.reinstatementPremiumPaid
        + reinstatementPremium layer (layerCeded layer st.remainingAggregate loss) }

/-! ## Towers -/

/-- Result of pushing one occurrence through a tower: how much was ceded, the
capacity that survives, and the reinstatement premium incurred. -/
structure TowerResult where
  /-- Total ceded across the tower. -/
  ceded : Nat
  /-- Aggregate capacity remaining in the tower's shared pool. -/
  capacity : Nat
  /-- Total reinstatement premium across the tower. -/
  premium : Nat
  deriving Repr, DecidableEq

/-- Walk a loss down a tower, layer by layer, consuming one shared aggregate
capacity pool.

Layers are applied in list order; each layer's available capacity is what the
layers above it left behind. -/
def towerStep (loss : Nat) : List XoLLayer → Nat → TowerResult
  | [], cap => { ceded := 0, capacity := cap, premium := 0 }
  | layer :: rest, cap =>
      let c := layerCeded layer cap loss
      let tail := towerStep loss rest (cap - c)
      { ceded := c + tail.ceded
        capacity := tail.capacity
        premium := reinstatementPremium layer c + tail.premium }

/-- Total amount ceded by a tower for one occurrence. -/
def towerCeded (layers : List XoLLayer) (cap loss : Nat) : Nat :=
  (towerStep loss layers cap).ceded

/-- Apply one occurrence to a whole tower, returning the new state and the total
ceded amount. -/
def applyOccurrenceToTower (layers : List XoLLayer) (st : TreatyState) (loss : Nat) :
    TreatyState × Nat :=
  let r := towerStep loss layers st.remainingAggregate
  ({ remainingAggregate := r.capacity
     totalCededPaid := st.totalCededPaid + r.ceded
     totalRetainedByCedent := st.totalRetainedByCedent + (loss - r.ceded)
     reinstatementPremiumPaid := st.reinstatementPremiumPaid + r.premium },
   r.ceded)

/-- The retention of the lowest layer, i.e. where a tower starts to respond. -/
def firstRetention : List XoLLayer → Nat
  | [] => 0
  | layer :: _ => layer.retention

/-- A tower is well formed when its layers attach above the top of the layer
below, so no loss is paid twice. -/
abbrev TowerDisjoint : List XoLLayer → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a.retention + a.limit ≤ b.retention ∧ TowerDisjoint (b :: rest)

/-- Executable checker for `TowerDisjoint`, so towers can be validated at runtime. -/
def towerDisjointCheck : List XoLLayer → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest =>
      decide (a.retention + a.limit ≤ b.retention) && towerDisjointCheck (b :: rest)

theorem towerDisjointCheck_eq_true_iff (l : List XoLLayer) :
    towerDisjointCheck l = true ↔ TowerDisjoint l := by
  induction l with
  | nil => simp [towerDisjointCheck, TowerDisjoint]
  | cons a rest ih =>
    cases rest with
    | nil => simp [towerDisjointCheck, TowerDisjoint]
    | cons b rest' =>
      simp [towerDisjointCheck, TowerDisjoint, ih, Bool.and_eq_true]

instance instDecidableTowerDisjoint (l : List XoLLayer) : Decidable (TowerDisjoint l) :=
  decidable_of_iff (towerDisjointCheck l = true) (towerDisjointCheck_eq_true_iff l)

/-- Starting state for a tower: the sum of the layers' aggregate capacities. -/
def initialStateTower (layers : List XoLLayer) : TreatyState :=
  { remainingAggregate := (layers.map aggregateCapacity).sum
    totalCededPaid := 0
    totalRetainedByCedent := 0
    reinstatementPremiumPaid := 0 }

/-! ## Hours clause -/

/-- Predicate: a certified event falls inside the `hours`-hour window that opens
at hour `start`. Windows are half-open: `[start, start + hours)`. -/
def inWindow (start hours : Nat) (e : LossEvent) : Bool :=
  e.isCertified && decide (start ≤ e.timestampHours) && decide (e.timestampHours < start + hours)

/-- The certified events inside a window. -/
def windowEvents (events : List LossEvent) (start hours : Nat) : List LossEvent :=
  events.filter (inWindow start hours)

/-- Total certified ground-up loss inside a window. -/
def windowLoss (events : List LossEvent) (start hours : Nat) : Nat :=
  (windowEvents events start hours).foldl (fun acc e => acc + e.groundUpLoss) 0

/-- Largest window loss over all window starts anchored on a reported event.

This is the hours-clause aggregate: the loss treated as a single occurrence. -/
def maxWindowLoss (events : List LossEvent) (hours : Nat) : Nat :=
  events.foldl (fun acc e => max acc (windowLoss events e.timestampHours hours)) 0

/-- Aggregate a set of reported events into occurrences using an hours clause.

Note the shape of the contract: the *window length* is a treaty term, but which
event anchors the window is a `TreatySubjectivity` question. This function takes
the conservative reading (the worst anchor) and documents it; a certified
aggregation decision should be supplied as an `OracleAnswer`. -/
def aggregateUnderHoursClause (events : List LossEvent) (hours : Nat) : Nat :=
  maxWindowLoss events hours

@[simp] theorem windowLoss_nil (start hours : Nat) : windowLoss [] start hours = 0 := rfl

@[simp] theorem maxWindowLoss_nil (hours : Nat) : maxWindowLoss [] hours = 0 := rfl

end ReinsuranceLean
