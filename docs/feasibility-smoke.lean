/- Mathlib-free baseline: clamps, XL recovery, pro-rata cession, list aggregation. -/
def clamp (x lo hi : Nat) : Nat := min hi (max lo x)

theorem clamp_le_hi (x lo hi : Nat) : clamp x lo hi ≤ hi := by
  unfold clamp; exact Nat.min_le_left _ _

theorem le_clamp (x lo hi : Nat) (h1 : lo ≤ x) (h2 : x ≤ hi) : clamp x lo hi = x := by
  unfold clamp; omega

theorem clamp_mono (lo hi a b : Nat) (h : a ≤ b) : clamp a lo hi ≤ clamp b lo hi := by
  unfold clamp; omega

def xlRecovery (loss att lim : Nat) : Nat := clamp (loss - att) 0 lim

theorem xl_le_limit (loss att lim : Nat) : xlRecovery loss att lim ≤ lim := clamp_le_hi _ _ _

theorem xl_mono (att lim a b : Nat) (h : a ≤ b) : xlRecovery a att lim ≤ xlRecovery b att lim := by
  unfold xlRecovery; exact clamp_mono _ _ _ _ (Nat.sub_le_sub_right h att)

theorem xl_zero_below_att (loss att lim : Nat) (h : loss ≤ att) : xlRecovery loss att lim = 0 := by
  unfold xlRecovery clamp
  rw [Nat.sub_eq_zero_of_le h]; omega

theorem xl_capped_above (loss att lim : Nat) (h : att + lim ≤ loss) :
    xlRecovery loss att lim = lim := by
  unfold xlRecovery clamp
  have : lim ≤ loss - att := by omega
  omega

def cede (loss bps : Nat) : Nat := loss * bps / 10000

theorem cede_le (loss bps : Nat) (h : bps ≤ 10000) : cede loss bps ≤ loss := by
  unfold cede
  exact Nat.div_le_of_le_mul (by
    calc loss * bps ≤ loss * 10000 := Nat.mul_le_mul_left _ h
      _ = 10000 * loss := Nat.mul_comm _ _)

theorem cede_full (loss : Nat) : cede loss 10000 = loss := by
  unfold cede
  rw [Nat.mul_comm loss 10000]
  exact Nat.mul_div_right loss (by decide : 0 < 10000)

theorem cede_mono (a b bps : Nat) (h : a ≤ b) : cede a bps ≤ cede b bps := by
  unfold cede; exact Nat.div_le_div_right (Nat.mul_le_mul_right _ h)

def totalLoss : List Nat → Nat
  | [] => 0
  | x :: xs => x + totalLoss xs

theorem totalLoss_append (xs ys : List Nat) : totalLoss (xs ++ ys) = totalLoss xs + totalLoss ys := by
  induction xs with
  | nil => simp [totalLoss]
  | cons x xs ih => simp [totalLoss, ih, Nat.add_assoc]

theorem totalLoss_cons (x : Nat) (xs : List Nat) : totalLoss (x :: xs) = x + totalLoss xs := rfl

#eval xlRecovery 150000 100000 30000
#eval cede 1000000 2500
#eval totalLoss [120000, 80000, 45000]
