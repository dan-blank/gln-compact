import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Statement

namespace AbsoluteGrothendieck.PuncturedLineGroup.CoverDescent₂
open Polynomial Cardinal

theorem mem_of_isAlgClosed_subfield_of_root {Ω : Type} [Field Ω] (A : Subfield Ω) (hA : IsAlgClosed A) (P : Polynomial Ω) (hP : P ≠ 0)
    (hc : ∀ i : ℕ, P.coeff i ∈ A) (z : Ω) (hz : P.eval z = 0) : z ∈ A := by
  have h1 : P ∈ lifts A.subtype := (lifts_iff_coeff_lifts P).2 fun i => ⟨⟨_, hc i⟩, rfl⟩
  obtain ⟨Q, rfl⟩ := (mem_lifts P).1 h1
  have hQ : Q ≠ 0 := by rintro rfl; simp at hP
  obtain ⟨x, hx⟩ := (IsAlgClosed.splits Q).mem_range_of_isRoot hQ (i := A.subtype) (x := z) hz
  rw [← hx]; exact x.2

theorem exists_ringEquiv_moves_transcendental {K : Type} [Field K] [CharZero K] [IsAlgClosed K] (k : Subfield K) (c : K)
    (hc : Transcendental k c) : ∃ σ : K ≃+* K, (∀ a ∈ k, σ a = a) ∧ σ c ≠ c := by
  have h0 : c ≠ 0 := by rintro rfl; exact hc isAlgebraic_zero
  have hs : AlgebraicIndepOn k id ({c} : Set K) := by
    unfold AlgebraicIndepOn
    exact (algebraicIndependent_unique_type_iff).2 hc
  obtain ⟨t, hct, ht⟩ := exists_isTranscendenceBasis_superset hs
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let n : MvPolynomial t k →ₐ[k] MvPolynomial t k := MvPolynomial.aeval fun i => -MvPolynomial.X i
  have hn : n.comp n = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [n]
  let e0 : MvPolynomial t k ≃ₐ[k] MvPolynomial t k := AlgEquiv.ofAlgHom n n hn hn
  let e := (ht.1.aevalEquiv.symm.trans e0).trans ht.1.aevalEquiv
  have key : ∀ q : MvPolynomial t k, IsAlgClosure.equivOfEquiv K K e.toRingEquiv
      (MvPolynomial.aeval ((↑) : t → K) q) = MvPolynomial.aeval ((↑) : t → K) (n q) := by
    intro q
    rw [← ht.1.algebraMap_aevalEquiv, IsAlgClosure.equivOfEquiv_algebraMap, ← ht.1.algebraMap_aevalEquiv]
    congr 1
    simp [e, e0]
  refine ⟨IsAlgClosure.equivOfEquiv K K e.toRingEquiv, fun a ha => ?_, ?_⟩
  · have := key (MvPolynomial.C ⟨a, ha⟩)
    simp only [n, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq] at this
    exact this
  · have := key (MvPolynomial.X ⟨c, hct rfl⟩)
    simp only [n, MvPolynomial.aeval_X, map_neg] at this
    rw [this]
    intro h
    exact h0 (neg_eq_self.1 h)

end AbsoluteGrothendieck.PuncturedLineGroup.CoverDescent₂
