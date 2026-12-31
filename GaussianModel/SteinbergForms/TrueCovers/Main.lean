import GaussianModel.SteinbergForms.TrueCovers.Statement.Covers
import GaussianModel.SteinbergForms.TrueCovers.Patching.Main
import GaussianModel.SteinbergForms.TrueCovers.StandardLFunction.Main
import GaussianModel.SteinbergForms.TrueCovers.StandardLFunction.RealGammaFactor
import GaussianModel.SteinbergForms.TrueCovers.Infinity.Main
import GaussianModel.LanglandsGroup.Main

namespace SteinbergForms.Actual
open GaussianFoundations GaussianFoundations.Integers Filter LanglandsGroupTheory SteinbergForms.Statement
open GaussianFoundations.Ideles (Place pnorm)
open SteinbergRankThree.Statement (charAt)
variable {F : Type} [Field F] [NumberField F] {α : Place F → Multiset ℂ} {L : Lin} [World L] [Integers.Large L]

variable [HasCovers]

theorem trueCovers : TrueCovers := fun _ _ _ _ ⟨_, _, _, _, _, a, st, r, e⟩ _ _ _ _ _ _ h abs => ⟨((Analysis.represents_one h).absolute abs).1, fun Λ =>
  have ⟨ρ, k, s⟩ := HasCovers.out Λ h abs a st r; ⟨_, ρ, Λ.eventually_exists.and (e ▸ k), s⟩⟩

end SteinbergForms.Actual
