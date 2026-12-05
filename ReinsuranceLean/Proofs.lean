/-
  ReinsuranceLean.Proofs

  The verified core of the library. Every theorem below is closed by the Lean 4
  kernel: there are no unproved placeholders, no added assumptions and no
  compiler-trust shortcuts anywhere in this file.

  The four headline invariants:

  1. `xol_aggregate_cap_invariant` -- aggregate capacity is conserved exactly.
  2. `xol_loss_conservation`      -- retained + ceded == ground-up loss.
  3. `xol_zero_loss_noop`         -- a zero loss is a no-op with zero premium.
  4. `quota_share_bounded_cession`-- a share of at most 100% never over-cedes.
-/
import ReinsuranceLean.Basic
import ReinsuranceLean.XoL
import ReinsuranceLean.QuotaShare

namespace ReinsuranceLean

/-! ## Projection lemmas

These make the state transitions rewrite cleanly, so the arithmetic obligations
below are plain linear integer goals for `omega`. -/

@[simp] theorem applyOccurrenceToLayer_remaining (layer : XoLLayer) (st : TreatyState)
    (loss : Nat) :
    (applyOccurrenceToLayer layer st loss).remainingAggregate
      = st.remainingAggregate - layerCeded layer st.remainingAggregate loss := rfl

@[simp] theorem applyOccurrenceToLayer_ceded (layer : XoLLayer) (st : TreatyState)
    (loss : Nat) :
    (applyOccurrenceToLayer layer st loss).totalCededPaid
      = st.totalCededPaid + layerCeded layer st.remainingAggregate loss := rfl

@[simp] theorem applyOccurrenceToLayer_retained (layer : XoLLayer) (st : TreatyState)
    (loss : Nat) :
    (applyOccurrenceToLayer layer st loss).totalRetainedByCedent
      = st.totalRetainedByCedent + (loss - layerCeded layer st.remainingAggregate loss) := rfl

@[simp] theorem applyOccurrenceToLayer_premium (layer : XoLLayer) (st : TreatyState)
    (loss : Nat) :
    (applyOccurrenceToLayer layer st loss).reinstatementPremiumPaid
      = st.reinstatementPremiumPaid
          + reinstatementPremium layer (layerCeded layer st.remainingAggregate loss) := rfl

/-! ## Bounds on a single layer's cession -/

/-- A layer never cedes more than the aggregate capacity it has left. -/
theorem layerCeded_le_capacity (layer : XoLLayer) (capacity loss : Nat) :
    layerCeded layer capacity loss ≤ capacity :=
  Nat.min_le_right _ _

/-- A layer never cedes more than the ground-up loss it is applied to. -/
theorem layerCeded_le_loss (layer : XoLLayer) (capacity loss : Nat) :
    layerCeded layer capacity loss ≤ loss := by
  unfold layerCeded
  exact Nat.le_trans (Nat.min_le_left _ _)
    (Nat.le_trans (Nat.min_le_left _ _) (Nat.sub_le loss layer.retention))

/-- A layer never cedes more than its own per-occurrence limit. -/
theorem layerCeded_le_limit (layer : XoLLayer) (capacity loss : Nat) :
    layerCeded layer capacity loss ≤ layer.limit := by
  unfold layerCeded
  exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)

/-- A layer never cedes more than the excess of the loss over retention. -/
theorem layerCeded_le_excess (layer : XoLLayer) (capacity loss : Nat) :
    layerCeded layer capacity loss ≤ loss - layer.retention := by
  unfold layerCeded
  exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)

/-! ## Invariant 1: aggregate capacity is conserved -/

/-- Folding any sequence of occurrences through a layer preserves the aggregate
capacity identity. This is the inductive engine behind
`xol_aggregate_cap_invariant`. -/
theorem fold_preserves_capacity (layer : XoLLayer) (losses : List Nat) (st : TreatyState)
    (h : st.totalCededPaid + st.remainingAggregate = aggregateCapacity layer) :
    (losses.foldl (fun s l => applyOccurrenceToLayer layer s l) st).totalCededPaid
        + (losses.foldl (fun s l => applyOccurrenceToLayer layer s l) st).remainingAggregate
      = aggregateCapacity layer := by
  induction losses generalizing st with
  | nil => simpa using h
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    refine ih _ ?_
    have hc := layerCeded_le_capacity layer st.remainingAggregate hd
    simp only [applyOccurrenceToLayer_remaining, applyOccurrenceToLayer_ceded]
    omega

/-- **Invariant 1.** For any list of ground-up losses applied in order, the amount
the reinsurer has paid plus the aggregate capacity still standing equals the
layer's total aggregate capacity `limit * (1 + reinstatements)`.

Nothing is created and nothing leaks: a layer can pay out at most one limit per
reinstatement purchased, and every dollar paid consumes exactly one dollar of
capacity. -/
theorem xol_aggregate_cap_invariant (layer : XoLLayer) (losses : List Nat) :
    let finalState :=
      losses.foldl (fun st loss => applyOccurrenceToLayer layer st loss) (initialState layer)
    finalState.totalCededPaid + finalState.remainingAggregate
      = layer.limit * (1 + layer.reinstatements) := by
  have hstart : (initialState layer).totalCededPaid + (initialState layer).remainingAggregate
      = aggregateCapacity layer := by
    simp [initialState]
  have h := fold_preserves_capacity layer losses (initialState layer) hstart
  simpa [aggregateCapacity] using h

/-- Corollary: total ceded is bounded by aggregate capacity. -/
theorem xol_ceded_le_capacity (layer : XoLLayer) (losses : List Nat) :
    (losses.foldl (fun st loss => applyOccurrenceToLayer layer st loss)
        (initialState layer)).totalCededPaid
      ≤ layer.limit * (1 + layer.reinstatements) := by
  have hinv := xol_aggregate_cap_invariant layer losses
  dsimp only at hinv
  omega

/-! ## Invariant 2: loss conservation -/

/-- **Invariant 2.** For a single occurrence, the loss the cedent retains plus the
loss the reinsurer pays equals the ground-up loss exactly.

The identity is stated on the *increments* of `TreatyState`, so it composes over
a sequence of events: apply it once per event and the book stays balanced. -/
theorem xol_loss_conservation (layer : XoLLayer) (st : TreatyState) (loss : Nat) :
    ((applyOccurrenceToLayer layer st loss).totalRetainedByCedent - st.totalRetainedByCedent)
        + ((applyOccurrenceToLayer layer st loss).totalCededPaid - st.totalCededPaid)
      = loss := by
  have hc := layerCeded_le_loss layer st.remainingAggregate loss
  simp only [applyOccurrenceToLayer_retained, applyOccurrenceToLayer_ceded]
  omega

/-- The same conservation law in the form the contract is usually written:
retained + payout = ground-up loss. -/
theorem xol_loss_conservation_iff (layer : XoLLayer) (capacity loss : Nat) :
    (loss - layerCeded layer capacity loss) + layerCeded layer capacity loss = loss := by
  have hc := layerCeded_le_loss layer capacity loss
  omega

/-- Corollary: the cedent's cumulative retained loss after a sequence of events is
the sum of the ground-up losses minus the cumulative cession. -/
theorem fold_retained_add_ceded (layer : XoLLayer) (losses : List Nat) (st : TreatyState) :
    (losses.foldl (fun s l => applyOccurrenceToLayer layer s l) st).totalRetainedByCedent
        + (losses.foldl (fun s l => applyOccurrenceToLayer layer s l) st).totalCededPaid
      = st.totalRetainedByCedent + st.totalCededPaid + losses.sum := by
  induction losses generalizing st with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.sum_cons]
    rw [ih]
    have hc := layerCeded_le_loss layer st.remainingAggregate hd
    simp only [applyOccurrenceToLayer_retained, applyOccurrenceToLayer_ceded]
    omega

/-- Corollary: retained plus ceded over the whole book equals the sum of all
ground-up losses. -/
theorem xol_retained_add_ceded (layer : XoLLayer) (losses : List Nat) :
    (losses.foldl (fun st loss => applyOccurrenceToLayer layer st loss)
        (initialState layer)).totalRetainedByCedent
      + (losses.foldl (fun st loss => applyOccurrenceToLayer layer st loss)
          (initialState layer)).totalCededPaid
      = losses.sum := by
  have h := fold_retained_add_ceded layer losses (initialState layer)
  simpa [initialState] using h

/-! ## Invariant 3: a zero loss is a no-op -/

/-- A zero ground-up loss leaves the layer's cession at zero. -/
theorem layerCeded_zero (layer : XoLLayer) (capacity : Nat) :
    layerCeded layer capacity 0 = 0 := by
  simp [layerCeded]

/-- A zero cession attracts zero reinstatement premium, whether or not the layer
has reinstatements. -/
theorem reinstatementPremium_zero (layer : XoLLayer) :
    reinstatementPremium layer 0 = 0 := by
  unfold reinstatementPremium
  by_cases h : layer.reinstatements = 0
  · simp [h]
  · simp [h]

/-- **Invariant 3.** A zero ground-up loss leaves `TreatyState` completely
unchanged, and therefore incurs zero reinstatement premium. -/
theorem xol_zero_loss_noop (layer : XoLLayer) (st : TreatyState) :
    applyOccurrenceToLayer layer st 0 = st := by
  have h : layerCeded layer st.remainingAggregate 0 = 0 := layerCeded_zero layer _
  cases st with
  | mk rem ced ret prem =>
    show ({ remainingAggregate := rem - layerCeded layer rem 0
            totalCededPaid := ced + layerCeded layer rem 0
            totalRetainedByCedent := ret + (0 - layerCeded layer rem 0)
            reinstatementPremiumPaid :=
              prem + reinstatementPremium layer (layerCeded layer rem 0) } : TreatyState)
          = { remainingAggregate := rem, totalCededPaid := ced,
              totalRetainedByCedent := ret, reinstatementPremiumPaid := prem }
    rw [h, reinstatementPremium_zero]
    simp

/-- The premium component of Invariant 3, stated on its own. -/
theorem xol_zero_loss_no_premium (layer : XoLLayer) (st : TreatyState) :
    (applyOccurrenceToLayer layer st 0).reinstatementPremiumPaid
      = st.reinstatementPremiumPaid := by
  rw [xol_zero_loss_noop]

/-! ## Invariant 4: quota-share cession is bounded -/

/-- **Invariant 4.** A quota share of at most 100% never cedes more than the
ground-up loss, with or without a per-occurrence cap. -/
theorem quota_share_bounded_cession (t : QuotaShareTreaty) (loss : Nat)
    (h : t.cessionBps ≤ 10000) : cedeLoss t loss ≤ loss := by
  unfold cedeLoss
  split
  · exact Nat.le_trans (Nat.min_le_left _ _) (applyBps_le_self h)
  · exact applyBps_le_self h

/-- Companion: retained quota-share loss plus ceded loss is the ground-up loss. -/
theorem quota_share_loss_conservation (t : QuotaShareTreaty) (loss : Nat)
    (h : t.cessionBps ≤ 10000) : retainedLoss t loss + cedeLoss t loss = loss := by
  unfold retainedLoss
  have := quota_share_bounded_cession t loss h
  omega

/-- Companion: ceded premium never exceeds gross premium. -/
theorem quota_share_premium_bounded (t : QuotaShareTreaty) (premium : Nat)
    (h : t.cessionBps ≤ 10000) : cedePremium t premium ≤ premium := by
  unfold cedePremium
  exact applyBps_le_self h

/-! ## Tower invariants -/

/-- A tower never cedes more than the shared capacity pool it started with. -/
theorem towerStep_ceded_le_capacity (loss : Nat) (layers : List XoLLayer) (cap : Nat) :
    (towerStep loss layers cap).ceded ≤ cap := by
  induction layers generalizing cap with
  | nil => simp [towerStep]
  | cons layer rest ih =>
    simp only [towerStep]
    have h1 := layerCeded_le_capacity layer cap loss
    have h2 := ih (cap - layerCeded layer cap loss)
    omega

/-- A tower never increases the capacity pool. -/
theorem towerStep_capacity_le (loss : Nat) (layers : List XoLLayer) (cap : Nat) :
    (towerStep loss layers cap).capacity ≤ cap := by
  induction layers generalizing cap with
  | nil => simp [towerStep]
  | cons layer rest ih =>
    simp only [towerStep]
    exact Nat.le_trans (ih (cap - layerCeded layer cap loss))
      (Nat.sub_le cap (layerCeded layer cap loss))

/-- **Tower bound.** For a well-formed (non-overlapping) tower, the total ceded for
one occurrence never exceeds the ground-up loss, so the tower's retention plus its
recovery is exactly the loss. -/
theorem towerStep_ceded_le_of_disjoint (loss : Nat) (layers : List XoLLayer) (cap : Nat)
    (h : TowerDisjoint layers) :
    (towerStep loss layers cap).ceded ≤ loss - firstRetention layers := by
  induction layers generalizing cap with
  | nil => simp [towerStep, firstRetention]
  | cons layer rest ih =>
    cases rest with
    | nil =>
      have ha2 := layerCeded_le_excess layer cap loss
      show layerCeded layer cap loss
          + (towerStep loss [] (cap - layerCeded layer cap loss)).ceded ≤ loss - layer.retention
      rw [show (towerStep loss [] (cap - layerCeded layer cap loss)).ceded = 0 from rfl]
      omega
    | cons b rest' =>
      have hd : layer.retention + layer.limit ≤ b.retention := h.1
      have hrest : TowerDisjoint (b :: rest') := h.2
      have ihb := ih (cap - layerCeded layer cap loss) hrest
      simp only [firstRetention] at ihb
      have hsub : loss - b.retention ≤ loss - layer.retention - layer.limit := by omega
      have ha1 := layerCeded_le_limit layer cap loss
      have ha2 := layerCeded_le_excess layer cap loss
      have he : (towerStep loss (b :: rest') (cap - layerCeded layer cap loss)).ceded
          ≤ loss - layer.retention - layer.limit := Nat.le_trans ihb hsub
      show layerCeded layer cap loss
          + (towerStep loss (b :: rest') (cap - layerCeded layer cap loss)).ceded
          ≤ loss - layer.retention
      by_cases hl : layer.limit ≤ loss - layer.retention
      · calc layerCeded layer cap loss
              + (towerStep loss (b :: rest') (cap - layerCeded layer cap loss)).ceded
            ≤ layer.limit + (loss - layer.retention - layer.limit) := Nat.add_le_add ha1 he
          _ = loss - layer.retention := by omega
      · have hlt : loss - layer.retention < layer.limit := Nat.lt_of_not_le hl
        have hz : loss - layer.retention - layer.limit = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
        have he0 : (towerStep loss (b :: rest') (cap - layerCeded layer cap loss)).ceded = 0 :=
          Nat.le_zero.mp (by rw [← hz]; exact he)
        rw [he0, Nat.add_zero]
        exact ha2

/-- **Tower conservation.** For a well-formed tower, retained plus ceded equals the
ground-up loss for every occurrence. -/
theorem tower_loss_conservation (layers : List XoLLayer) (st : TreatyState) (loss : Nat)
    (h : TowerDisjoint layers) :
    ((applyOccurrenceToTower layers st loss).1.totalRetainedByCedent - st.totalRetainedByCedent)
        + ((applyOccurrenceToTower layers st loss).1.totalCededPaid - st.totalCededPaid)
      = loss := by
  have hbound : towerCeded layers st.remainingAggregate loss ≤ loss :=
    Nat.le_trans (towerStep_ceded_le_of_disjoint loss layers st.remainingAggregate h)
      (Nat.sub_le loss _)
  unfold applyOccurrenceToTower towerCeded at *
  dsimp only
  omega

/-! ## Tower aggregate invariants

`xol_aggregate_cap_invariant` covers a single layer. The theorems below close the
same gap for a whole tower: the shared capacity pool is conserved across any
sequence of occurrences, and the book-level cession can never exceed the
ground-up losses that drove it.

These matter because the tower is what `ReinsuranceLean.Examples` actually runs;
before this section, capacity conservation was only proved one layer at a time.
-/

/-- `towerStep` consumes exactly the capacity it cedes: what is left plus what
was paid is the pool it started with. -/
theorem towerStep_capacity_add_ceded (loss : Nat) (layers : List XoLLayer) (cap : Nat) :
    (towerStep loss layers cap).capacity + (towerStep loss layers cap).ceded = cap := by
  induction layers generalizing cap with
  | nil => simp [towerStep]
  | cons layer rest ih =>
    have h := ih (cap - layerCeded layer cap loss)
    have hc := layerCeded_le_capacity layer cap loss
    simp only [towerStep]
    omega

/-- Folding occurrences through a tower preserves the capacity identity: cession
plus remaining capacity is the pool the fold started with. -/
theorem tower_fold_preserves_capacity (layers : List XoLLayer) (losses : List Nat)
    (st : TreatyState) :
    (losses.foldl (fun s l => (applyOccurrenceToTower layers s l).1) st).totalCededPaid
        + (losses.foldl (fun s l => (applyOccurrenceToTower layers s l).1) st).remainingAggregate
      = st.totalCededPaid + st.remainingAggregate := by
  induction losses generalizing st with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rw [ih (applyOccurrenceToTower layers st hd).1]
    have hstep := towerStep_capacity_add_ceded hd layers st.remainingAggregate
    dsimp only [applyOccurrenceToTower] at hstep ⊢
    omega

/-- **Tower capacity invariant.** Over any sequence of ground-up losses, the
tower's cumulative cession plus the shared capacity still standing equals the
pool it started with, `Σ limit * (1 + reinstatements)` over the layers. -/
theorem tower_aggregate_cap_invariant (layers : List XoLLayer) (losses : List Nat) :
    let finalState :=
      losses.foldl (fun st l => (applyOccurrenceToTower layers st l).1) (initialStateTower layers)
    finalState.totalCededPaid + finalState.remainingAggregate
      = (layers.map aggregateCapacity).sum := by
  have h := tower_fold_preserves_capacity layers losses (initialStateTower layers)
  simpa [initialStateTower] using h

/-- A single occurrence never cedes more than its own ground-up loss, for a
well-formed tower. -/
theorem tower_occurrence_ceded_le_loss (layers : List XoLLayer) (st : TreatyState)
    (loss : Nat) (h : TowerDisjoint layers) :
    (applyOccurrenceToTower layers st loss).1.totalCededPaid ≤ st.totalCededPaid + loss := by
  have hb : (towerStep loss layers st.remainingAggregate).ceded ≤ loss :=
    Nat.le_trans (towerStep_ceded_le_of_disjoint loss layers st.remainingAggregate h)
      (Nat.sub_le loss _)
  dsimp only [applyOccurrenceToTower]
  omega

/-- **Tower book bound.** For a well-formed tower, cumulative cession over any
sequence of occurrences never exceeds the sum of the ground-up losses. -/
theorem tower_fold_ceded_le_ground_up (layers : List XoLLayer) (losses : List Nat)
    (st : TreatyState) (h : TowerDisjoint layers) :
    (losses.foldl (fun s l => (applyOccurrenceToTower layers s l).1) st).totalCededPaid
      ≤ st.totalCededPaid + losses.sum := by
  induction losses generalizing st with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.sum_cons]
    have hstep := ih (applyOccurrenceToTower layers st hd).1
    have hb := tower_occurrence_ceded_le_loss layers st hd h
    omega

/-- **Tower book conservation.** For a well-formed tower, cumulative retained plus
cumulative ceded equals the sum of all ground-up losses. -/
theorem tower_fold_retained_add_ceded (layers : List XoLLayer) (losses : List Nat)
    (st : TreatyState) (h : TowerDisjoint layers) :
    (losses.foldl (fun s l => (applyOccurrenceToTower layers s l).1) st).totalRetainedByCedent
        + (losses.foldl (fun s l => (applyOccurrenceToTower layers s l).1) st).totalCededPaid
      = st.totalRetainedByCedent + st.totalCededPaid + losses.sum := by
  induction losses generalizing st with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.sum_cons]
    rw [ih (applyOccurrenceToTower layers st hd).1]
    have hb : (towerStep hd layers st.remainingAggregate).ceded ≤ hd :=
      Nat.le_trans (towerStep_ceded_le_of_disjoint hd layers st.remainingAggregate h)
        (Nat.sub_le hd _)
    dsimp only [applyOccurrenceToTower]
    omega

/-- A larger ground-up loss never lowers a layer's cession, at fixed capacity.
This is the monotonicity an underwriter assumes when a loss estimate is revised
upwards. -/
theorem layerCeded_mono_loss (layer : XoLLayer) (capacity : Nat) {a b : Nat} (h : a ≤ b) :
    layerCeded layer capacity a ≤ layerCeded layer capacity b := by
  unfold layerCeded
  have h1 : a - layer.retention ≤ b - layer.retention := Nat.sub_le_sub_right h _
  have h2 : min (a - layer.retention) layer.limit ≤ min (b - layer.retention) layer.limit :=
    Nat.le_min.mpr
      ⟨ Nat.le_trans (Nat.min_le_left _ _) h1
      , Nat.min_le_right _ _ ⟩
  exact Nat.le_min.mpr
    ⟨ Nat.le_trans (Nat.min_le_left _ _) h2
    , Nat.min_le_right _ _ ⟩

end ReinsuranceLean
