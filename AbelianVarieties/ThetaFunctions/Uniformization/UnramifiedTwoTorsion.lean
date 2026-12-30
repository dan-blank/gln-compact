import AbelianVarieties.ThetaFunctions.ThetaModels.PadicNorms
import AbelianVarieties.ThetaFunctions.Ramification.PrimeOfPlace
import AbelianVarieties.ThetaFunctions.Places.ConjugatePrimes
import AbelianVarieties.ThetaFunctions.Uniformization.TorsionImage

open Five ThetaGeometricPoints TorusPolarisation.T AnalyticThetaSeries.K ThetaAlgebraization ConjugateThetaModels Matrix Module
noncomputable section
namespace ThetaUniformization.UniformizationLemmas

variable {K M : Fld} {A B C : AbVar K} {e : Qb →+* ℂ} {ε : ℚ → Qb} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : RationalVectorPair (Fin g) →+ ThetaGeometricPoints.Geo A}

theorem QuotientThetaModel.img (h : QuotientThetaModel A X π) (σ : Gal K) (a) : ∃ a', σ • π a = π a' := by
  obtain ⟨n, n0, k⟩ := quotientThetaModel_exists_nsmul_eq_zero h a
  obtain ⟨a', e⟩ := h.onto (σ • π a) (isOfFinAddOrder_iff_nsmul_eq_zero.2
    ⟨n, Nat.pos_of_ne_zero n0, by rw [← smul_comm, k, smul_zero]⟩)
  exact ⟨a', e.symm⟩

theorem QuotientThetaModel.two (h : QuotientThetaModel A X π) {j : ℕ} {P : ThetaGeometricPoints.Geo A} (p : 2 ^ j • P = 0) : ∃ a, π a = P :=
  h.onto P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, p⟩)

end ThetaUniformization.UniformizationLemmas

end
