import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.HodgeTateWeights.WeightVectors

namespace AbsoluteGrothendieck.NodalDataConverse.HodgeTateWeights₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
  AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂
open AbsoluteGrothendieck.L0 (chi)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {H0 : Subgroup (padicInertiaSubgroup p)}
variable {F : Type} [Group F] [TopologicalSpace F] {ρ : H0 →* MulAut F}
  {ι : Type} [Fintype ι] {e : ι → (⊤ : Subgroup F)} {π : ι → F → ℤ_[p]} {S : Set F}

theorem ht_dec (hp : p ≠ 2) (hH : IsOpen (H0 : Set (padicInertiaSubgroup p))) (hA : isJointlyContinuousAction p H0 F ρ) (hR : ht_Rep e π)
    (hinv : ∀ φ ∈ ht_K p S, ∀ (σ : H0) (z : F), φ (iso0_t (ρ σ z)) = φ (iso0_t z))
    (W : Submodule ℂ_[p] ((⊤ : Subgroup F) → ℂ_[p])) (hWH : W ≤ ContinuousPadicComplexHoms p ⊤) (hKW : ht_K p S ≤ W)
    (h : ∃ (r : ℕ) (φ : Fin r → (⊤ : Subgroup F) → ℂ_[p]) (k : Fin r → ℤ), (∀ i, φ i ∈ W ∧ (k i = 0 ∨ k i = 1) ∧
      ∀ σ : H0, ∀ d ∈ S, φ i (iso0_t (ρ σ d)) = cyclotomicCharPow p σ (k i) * (σ : padicInertiaSubgroup p) • φ i (iso0_t d)) ∧
      W ≤ ht_K p S ⊔ Submodule.span ℂ_[p] (Set.range φ)) :
    ∃ (r : ℕ) (b : Fin r → (⊤ : Subgroup F) → ℂ_[p]), (∀ j, b j ∈ W) ∧
      (∀ (σ : H0) j, ht_tw ρ σ (b j) = cyclotomicCharPow p σ 1 • b j) ∧
      W ≤ Submodule.span ℂ_[p] {q | q ∈ W ∧ ∀ σ, ht_tw ρ σ q - q ∈ ht_K p S} ⊔
        Submodule.span ℂ_[p] (Set.range b) := by
  obtain ⟨r, φ, k, hφ, hsp⟩ := h
  have hK : ht_K p S ≤ Submodule.span ℂ_[p] {q | q ∈ W ∧ ∀ σ, ht_tw ρ σ q - q ∈ ht_K p S} :=
    (killing_homs_le_span_twist_invariants hR hinv).trans (Submodule.span_mono fun g hg =>
      ⟨hKW hg.1, fun σ => by rw [hg.2, sub_self]; exact Submodule.zero_mem _⟩)
  have hb : ∀ i, ∃ b ∈ W, (∀ σ : H0, ht_tw ρ σ b = cyclotomicCharPow p σ 1 • b) ∧
      φ i - b ∈ Submodule.span ℂ_[p] {q | q ∈ W ∧ ∀ σ, ht_tw ρ σ q - q ∈ ht_K p S} := by
    intro i
    obtain ⟨h1, h2 | h2, h3⟩ := hφ i
    · refine ⟨0, W.zero_mem, fun σ => funext fun u => (ht_zeroFirstPair _).trans (mul_zero _).symm, ?_⟩
      rw [sub_zero]
      refine Submodule.subset_span ⟨h1, fun σ =>
        ⟨(ContinuousPadicComplexHoms p ⊤).sub_mem (ht_tw_hom hA (hWH h1) σ) (hWH h1), fun d hd => ?_⟩⟩
      change (σ : padicInertiaSubgroup p)⁻¹ • φ i (iso0_t (ρ σ d)) - _ = 0
      rw [h3 σ d hd, h2, chiPow_zero, one_mul, ht_sinv', sub_self]
    · rw [h2] at h3
      obtain ⟨g, hg, hg'⟩ := ht_lift hp hH hA hR hinv (hWH h1) h3
      refine ⟨φ i - g, W.sub_mem h1 (hKW hg), hg', ?_⟩
      rw [sub_sub_cancel]
      exact hK hg
  choose b hbW hb1 hb2 using hb
  refine ⟨r, b, hbW, fun σ j => hb1 j σ, hsp.trans (sup_le (hK.trans le_sup_left) (Submodule.span_le.2 ?_))⟩
  rintro _ ⟨i, rfl⟩
  exact Submodule.mem_sup.2 ⟨_, hb2 i, _, Submodule.subset_span ⟨i, rfl⟩, sub_add_cancel _ _⟩

theorem ht_eig {φ : (⊤ : Subgroup F) → ℂ_[p]} (hφ : isContinuousHomToCp p ⊤ φ) {k : ℤ}
    (h : ∀ σ : H0, ht_tw ρ σ φ = cyclotomicCharPow p σ k • φ) : isCyclotomicEigenHom p ρ ⊤ H0 k φ := by
  refine ⟨hφ, fun σ _ u _ => ?_⟩
  have h1 : (σ : padicInertiaSubgroup p)⁻¹ • φ (iso0_t (ρ σ u)) = cyclotomicCharPow p σ k * φ u := congrFun (h σ) u
  have h2 := congrArg (fun z : ℂ_[p] => (σ : padicInertiaSubgroup p) • z) h1
  simp only [inertia_smul_inv_smul_Cp, padicInertia_smul_mul, ht_fix] at h2
  exact h2

end
end AbsoluteGrothendieck.NodalDataConverse.HodgeTateWeights₂
