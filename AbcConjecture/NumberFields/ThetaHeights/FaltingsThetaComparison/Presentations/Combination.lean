module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Fourier

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

theorem biconeFourier_of_stages (hdOf : BiconeFourierDescentOf) (htOf : CyclotomicBiconeTwistOf)
    (heOf : BiconeFourierExpansionOf) (huOf : FourierUniquenessSiegelOf)
    (hcOf : BiconeFourierCoeffTwistOf) (hcomp : ∀ g M : ℕ, BiconeComponentsVanish g M)
    (hfin : ∀ g M : ℕ, MonomialFourierFinite g M) (hexp : ∀ g M : ℕ, MonomialThetaExpansion g M)
    (htor : TorusSeriesUnique) (hlat : ∀ g M : ℕ, MonomialFourierLattice g M)
    (hker : KernelSpanSubfield) (hmt : ∀ (g M : ℕ) (hM : 0 < M), MonomialFourierTwist g M hM)
    (hbt : ∀ g M : ℕ, BiconeTwistComponent g M) :
    (∀ g M : ℕ, BiconeFourierDescent g M) ∧
      ∀ (g M : ℕ) (hM : 0 < M), CyclotomicBiconeTwist g M hM := by
  have hE : ∀ g M : ℕ, BiconeFourierExpansion g M := fun g M => heOf g M (hfin g M) (hexp g M)
  have hU := huOf htor
  refine ⟨fun g M => hdOf g M (hcomp g M) (hfin g M) (hE g M) (hU g) (hlat g M) hker,
    fun g M hM => htOf g M hM (hcomp g M) (hfin g M) (hE g M) (hU g) (hlat g M)
      (hcOf g M hM (hfin g M) (hmt g M hM)) (hbt g M)⟩

end AbcNumberFields.ThetaHeights
