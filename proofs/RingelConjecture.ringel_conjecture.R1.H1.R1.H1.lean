import OMAReductions.R_RingelConjecture_ringel_conjecture_R1_H1_R1

-- Step RingelConjecture.ringel_conjecture.R1.H1.R1.H1: hypothesis H1 of reduction RingelConjecture.ringel_conjecture.R1.H1.R1
-- Credit: @benfavre
-- H1 := ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj], T.IsTree →     (∃ e : V ≃ Fin (Fintype.card V), ∀ u v, T.Adj u v ↔ (e u : ℕ) + 1 = e v ∨ (e v : ℕ) + 1 = e u) →     (∃ f : V → ℕ,       Function.Injective f ∧       (∀ v, f v ≤ T.edgeFinset.card) ∧       T.edgeFinset.image (fun e =>         e.lift ⟨fun u v => Int.natAbs ((f u : ℤ) - (f v : ℤ)),                 fun u v => by                   show ((f u : ℤ) - f v).natAbs = ((f v : ℤ) - f u).natAbs                   rw [← Int.natAbs_neg, neg_sub]⟩) = Finset.Icc 1 T.edgeFinset.card)

theorem OMA.solution : OMA.R_RingelConjecture_ringel_conjecture_R1_H1_R1.H1 := by
  unfold OMA.R_RingelConjecture_ringel_conjecture_R1_H1_R1.H1
  intro V _ _ T _ hT ⟨e, he⟩
  have hcard : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
  set m := T.edgeFinset.card with hm
  let g : ℕ → ℕ := fun k => if k % 2 = 0 then k / 2 else m - k / 2
  have hdiff : ∀ k, k + 1 < m + 1 → ((g k : ℤ) - g (k+1)).natAbs = m - k := by
    intro k hk
    simp only [g]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have h' : (k+1) % 2 = 1 := by omega
      rw [if_pos h, if_neg (by omega)]
      have : (k+1)/2 = k/2 := by omega
      rw [this]; omega
    · have h' : (k+1) % 2 = 0 := by omega
      rw [if_neg (by omega), if_pos h']
      omega
  refine ⟨fun v => g (e v), ?_, ?_, ?_⟩
  · intro u v huv
    apply e.injective
    apply Fin.ext
    have hu := (e u).isLt
    have hv := (e v).isLt
    simp only [g] at huv
    split_ifs at huv <;> omega
  · intro v
    have hv := (e v).isLt
    simp only [g]
    split_ifs <;> omega
  · ext d
    simp only [Finset.mem_image, Finset.mem_Icc, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨x, hx, rfl⟩
      induction x using Sym2.ind with
      | h u v =>
        rw [SimpleGraph.mem_edgeSet, he] at hx
        simp only [Sym2.lift_mk]
        rcases hx with h | h
        · have hv := (e v).isLt
          rw [← h, hdiff _ (by omega)]
          omega
        · have hu := (e u).isLt
          rw [← Int.natAbs_neg, neg_sub, ← h, hdiff _ (by omega)]
          omega
    · rintro ⟨h1, h2⟩
      have hk : m - d + 1 < Fintype.card V := by omega
      refine ⟨s(e.symm ⟨m - d, by omega⟩, e.symm ⟨m - d + 1, hk⟩), ?_, ?_⟩
      · rw [SimpleGraph.mem_edgeSet, he]
        left
        simp
      · simp only [Sym2.lift_mk, Equiv.apply_symm_apply]
        rw [hdiff _ (by omega)]
        omega
