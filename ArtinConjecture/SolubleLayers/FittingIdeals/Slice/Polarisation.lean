import ArtinConjecture.SolubleLayers.FittingIdeals.Slice.FrobeniusPolynomials
import ArtinConjecture.SolubleLayers.FittingIdeals.Slice.Rigidity
namespace ArtinSoluble.R.Nine
open Polynomial Iwasawa IsLocalRing

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {S : Set (Place p)} {Y : Slice D} (M : MainRep Y)
  {ρ : MatRep D.GK (ZMod p) M.A} {κ : Type} [Field κ] [Algebra M.A κ]

noncomputable def flip : MatRep D.GK (ZMod p) M.A := M.ρ.dual.conj D.c fun _ => D.conj_mem_K D.c_mem_F

theorem flip_apply (g : D.GK) : flip M g = (M.ρ (D.cK g)⁻¹).transpose := rfl

variable (hY : Y.Laws)
include hY

end ArtinSoluble.R.Nine
