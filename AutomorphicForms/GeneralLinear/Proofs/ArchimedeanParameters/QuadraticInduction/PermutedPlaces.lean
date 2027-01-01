import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.QuadraticInduction.InducedRestriction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.QuadraticInductionTheorem
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ArchimedeanParameters

section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

def cT (τ : F →+* ℂ) : EE F →+* ℝ := (Pi.evalRingHom _ ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩).comp (RingHom.fst _ _)

theorem exists_equiv_component_symm (A : UniformInfinitePlaces F ℝ (F →+* ℂ)) : ∃ ρ : (F →+* ℂ) ≃ (F →+* ℂ), ∀ τ y, cT τ (A.E.symm y) = y (ρ τ) := by
  have h1 : ∀ τ, ∃ j, ∀ y, cT τ (A.E.symm y) = y j := fun τ => ev_hom ((cT τ).comp A.E.symm.toRingHom)
  choose ρ hρ using h1
  have hi : Function.Injective ρ := by
    intro τ τ' h
    have h2 : ∀ x : EE F, cT τ x = cT τ' x := by
      intro x
      have := hρ τ (A.E x)
      rw [A.E.symm_apply_apply] at this
      rw [this, h, ← hρ τ' (A.E x), A.E.symm_apply_apply]
    have h3 := h2 (Pi.single ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩ 1, 0)
    have h4 : (⟨InfinitePlace.mk τ', IsTotallyReal.isReal _⟩ : {w : InfinitePlace F // w.IsReal}) = ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩ := by
      by_contra hne
      have e1 : cT τ ((Pi.single ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩ 1, 0) : EE F) = 1 := by
        show (Pi.single (M := fun _ : {w : InfinitePlace F // w.IsReal} => ℝ) _ (1 : ℝ)) _ = 1
        exact Pi.single_eq_same _ _
      have e2 : cT τ' ((Pi.single ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩ 1, 0) : EE F) = 0 := by
        show (Pi.single (M := fun _ : {w : InfinitePlace F // w.IsReal} => ℝ) _ (1 : ℝ)) _ = 0
        exact Pi.single_eq_of_ne hne _
      rw [e1, e2] at h3
      exact one_ne_zero h3
    have h5 : InfinitePlace.mk τ' = InfinitePlace.mk τ := congrArg Subtype.val h4
    rcases InfinitePlace.mk_eq_iff.1 h5 with h6 | h6
    · exact h6.symm
    · rw [ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal τ')] at h6
      exact h6.symm
  exact ⟨Equiv.ofBijective ρ (Finite.injective_iff_bijective.1 hi), hρ⟩

end

end GeneralLinearForms.Proofs₂.QuadraticInductionTheorem
