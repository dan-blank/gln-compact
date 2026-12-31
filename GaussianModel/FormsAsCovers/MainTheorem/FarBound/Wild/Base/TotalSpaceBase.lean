import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.TameFrames
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.MonomialPencils
import GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.ChartInclusion
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Majorant.UpperBound

noncomputable section

namespace FormsAsCovers.Summit.Far.Wild.Base

open GaussianFoundations.Laurent Grand Grand.Limit Filter FormsAsCovers.Graph FormsAsCovers.Period NumberField Model.Over
open Grand.Variety hiding Term
open GaussianFoundations (Lin World)

local notation "I" => ℕ × ℕ × ℕ

section
variable {P : Type} {d e : ℕ} [Meets e P] {W : Counted P} {W' : Source d} (f : W.Hom W')

abbrev inside (A : W.Atlas) : A.model.Over := ⟨W'.K, W'.F, f.change⟩

end

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} {𝓗 : Grand.Setting L (Graph.base n)} {S : Total.Surface L n}
  [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] (T : Total 𝓖 𝓗 S) (full : T.IsFull)

def chained : T.counted.Base 1 := T.tameBase full

abbrev chain (p : (chained T full).Place) : Chain (Graph.base n) := (T.place p.1).1.det

theorem val_lowExp (p φ) : (chained T full).counted.val p (T.lowExp full φ 0) = (chain T full p).val φ := (T.val_lowExp full p.1 φ 0).trans (by simp)

theorem isChains : IsChains (chain T full) where
  fixed _ := T.places.dets.fixed _
  unit f := let ⟨_, _, _, exp⟩ := Build.exists_exponent (HasField.pos (Graph.base n)).ne' 0; let ⟨φ, _, e⟩ := exp f; ⟨_, funext fun p => (val_lowExp T full p φ).trans (e _).symm⟩
  bound := T.bound_tameBase full

end FormsAsCovers.Summit.Far.Wild.Base
