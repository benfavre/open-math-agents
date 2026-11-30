import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H1_R1

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R2.H1.R1.H2: hypothesis H2 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R2.H1.R1
-- Credit: @benfavre
-- H2 := ∀ (A : Type) [AddCommGroup A], Module.finrank ℤ A ≠ 0 →   ∃ a : A, ∀ n : ℕ, n ≠ 0 → n • a ≠ 0

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H1_R1.H2 := by
  intro A _ hA
  by_contra hcon
  push_neg at hcon
  apply hA
  apply Module.finrank_eq_zero_of_rank_eq_zero
  rw [rank_eq_zero_iff]
  intro x
  obtain ⟨n, hn, hnx⟩ := hcon x
  refine ⟨(n : ℤ), by exact_mod_cast hn, ?_⟩
  rw [natCast_zsmul]
  exact hnx
