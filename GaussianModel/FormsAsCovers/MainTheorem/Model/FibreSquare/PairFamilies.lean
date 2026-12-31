import GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.Main
import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Line.CuspFormClass

namespace FormsAsCovers.Summit
open Grand Grand.Limit FormsAsCovers.Graph NumberField
open GaussianFoundations (Lin World)
open Twin (π)

variable {n : ℕ} [HasField n]

namespace Total
variable {L : Lin} [World L] [Arith L] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓖 : Grand.Setting L n} {𝓗 : Grand.Setting L (Graph.base n)}
  {S : Surface L n} (T : Total 𝓖 𝓗 S)

theorem det_twin (x : Twin T.under) (i j) : (T.place (π i x)).1.det = (T.place (π j x)).1.det := congrArg Prod.fst (x.base i j)

theorem extra_twin (x : Twin T.under) (i j) : (T.place (π i x)).2 = (T.place (π j x)).2 := congrArg (·.2) (x.base i j :)

variable {T} (h : T.HasSquare) {b : Option Bool} (ne : b ≠ some true) (i j : Fin 2)
include ne

theorem HasSquare.emb_base {ι : Type} [Finite ι] (A : Lin.Sub _ ι) : (h.hom i).emb (T.source.𝓚.emb b A) = (h.hom j).emb (T.source.𝓚.emb b A) :=
  ((Square.linkSmall h.full i).same b A).trans (.trans (congrArg (fun c => h.counted.𝓚.emb ⟨b, c⟩ A) (funext fun e => (ne e).elim)) ((Square.linkSmall h.full j).same b A).symm)

end Total
end FormsAsCovers.Summit
