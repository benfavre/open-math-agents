import OMAReductions.R_oeis_a109095_R1_H2_R1

-- Step oeis-a109095.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a109095.R1.H2.R1
-- Credit: @benfavre
-- H1 := ∀ N a b : ℕ, 2 ≤ a → a < N → 2 ≤ b → b < N →     Nat.factorial N = Nat.factorial a * Nat.factorial b → a ≤ b →     ¬ ∃ p : ℕ, p.Prime ∧ b < p ∧ p ≤ N

theorem OMA.solution : OMA.R_oeis_a109095_R1_H2_R1.H1 := by
  intro N a b _ _ _ _ hf hab ⟨p, hp, hbp, hpN⟩
  have h1 : p ∣ Nat.factorial N := (Nat.Prime.dvd_factorial hp).mpr hpN
  rw [hf] at h1
  rcases (Nat.Prime.dvd_mul hp).mp h1 with h | h
  · have := (Nat.Prime.dvd_factorial hp).mp h
    omega
  · have := (Nat.Prime.dvd_factorial hp).mp h
    omega
