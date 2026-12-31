import GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.PlaceExistence
import GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.CoverSquare
import GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.Existence
import GaussianModel.FormsAsCovers.Cover.Main

noncomputable section
namespace FormsAsCovers.Summit
open GaussianFoundations GaussianFoundations.Integers Grand FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Powers FormsAsCovers.Close Filter NumberField

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] (𝓖 : Grand.Setting L n)
  (𝓗 : Grand.Setting L (base n)) {Z : GaussianFoundations.Flow} {W : Integers.Cover (thetaCode L) Z} {Λ : LanglandsGroupTheory.Labels W (Fld n)} (Fr : Ideles.DegOne (Fld n) → flow Λ)
  (S : Finset (Ideles.Place (Fld n)))

structure OverCover where
  Y : GaussianFoundations.Flow
  cover : Integers.Cover (thetaCode L) Y
  lie : Y.Lie
  labels : LanglandsGroupTheory.Labels cover (Fld n)
  q : flow Λ →ₜ* flow labels
  restricts : Fast.IsRestriction q
  L' : Lin
  [world : World L']
  [sheaves : GaussianFoundations.Sheaves L']
  [places : GaussianFoundations.Places L']
  R : Realisation cover L'
  surface : Total.Surface L n
  field : surface.F = .of cover
  total : Total 𝓖 𝓗 surface
  good : Summit.Cover.IsGood R S (q ∘ Fr) total.base

namespace OverCover
attribute [instance] world sheaves places
variable {𝓖 𝓗 Fr S}

variable (𝓗 S)

end OverCover
end FormsAsCovers.Summit
