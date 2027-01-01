import GaussianModel.RankTwo.BaseField.RayClass.LargerCovers
import GaussianModel.RankTwo.BaseField.RayClass.ArtinMap
import GaussianModel.MaassForms.Congruence.Isogenies.Covers.GaloisGroupInvariance

noncomputable section
namespace RayClassTheory
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Places Filter Topology MeasureTheory Set
open GaussianFoundations.Ideles (Place pnorm DegOne)
open Maass.Legs hiding Splits
open Maass.Congruence (SameCover)
variable {L L' : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] [World L'] [Sheaves L'] [Places L'] [HasCopies L'] {F : Type} [Field F] [NumberField F]
  {Θ : Integers.Theta L} {Z : Flow} {div : Place F → L.Div} {N : Cover Θ Z} {φ : Ext L L'} {N' : Cover (Θ.map φ.weak) Z}

omit [HasCopies L] [HasCopies L'] in
theorem placesOver_periods_le (c : SameCover φ N N') (D p) {C : Set Z} (k : IsCompact C) :
    placesOver D p {v | ∃ u ∈ C, u ∈ N.act.periods v}ᶜ ≤ placesOver (φ.weak.primes D) p {v | ∃ u ∈ C, u ∈ N'.act.periods v}ᶜ :=
  (N.act.placesOver_periods_le φ.weak D p k).trans <| measure_mono fun _ => mt <| .imp fun u => .imp_right fun h _ _ _ m =>
    (congrArg _ (c.act u m)).symm.trans (h _ _ (c.mem m))

end RayClassTheory
