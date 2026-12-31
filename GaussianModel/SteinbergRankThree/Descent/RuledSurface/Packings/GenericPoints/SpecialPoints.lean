import GaussianModel.SteinbergRankThree.Shimura.FrobeniusFlow
import GaussianModel.SteinbergRankThree.Shimura.SpecialPoints.PairAction
import GaussianModel.Foundations.Motives.NumberFields.Embedding.Matrices

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Motives Module Special
open GaussianFoundations.Ideles (Idele Adele)
open Maass.Legs.ReciprocityClassField.ClassField (both ext_both)

variable {Z : Flow} (W : Weil Z) {F : Type} [Field F] [NumberField F]

theorem adeleNorm_aut_both (σ : F ≃ₐ[ℚ] F) (a) : adeleNorm (σ : F →+* F) (both F a) = both F (σ⁻¹ a.1, σ⁻¹ a.2) := by
  have key {K : Type} [Field K] [NumberField K] (f : K →+* F) (s : Function.Surjective f) (x) : adeleNorm f (adeleMap₃ f x) = x := by
    algebraize [f]
    have := adeleNorm_adeleMap (K := K) (F := F) x
    rwa [finrank_of_bijective_algebraMap ⟨f.injective, s⟩, pow_one] at this
  simpa using key (σ : F →+* F) σ.surjective (both F (σ⁻¹ a.1, σ⁻¹ a.2))

variable [Datum]

end SteinbergRankThree
