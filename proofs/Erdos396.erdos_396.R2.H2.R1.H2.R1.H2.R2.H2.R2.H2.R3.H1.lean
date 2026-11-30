import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2_H2_R3

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R2.H2.R2.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R2.H2.R2.H2.R3
-- Credit: @benfavre
-- H1 := ∀ n p i : ℕ, n % p = i → (n - i) / p = n / p

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2_H2_R3.H1 := by
  intro n p i h
  subst h
  rcases Nat.eq_zero_or_pos p with hp | hp
  · subst hp
    simp
  · have h1 : n - n % p = p * (n / p) := by
      have := Nat.div_add_mod n p
      omega
    rw [h1, Nat.mul_div_cancel_left _ hp]

