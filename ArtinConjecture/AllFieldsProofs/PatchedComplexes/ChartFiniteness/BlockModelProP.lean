import ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.BlockClosedFibre
import ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.BlockFibreFieldIndependence
import ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.PermutationChainsFree
import ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.GroupRingMinimalModel
import ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.BlockTensorRank
import ArtinConjecture.AllFieldsProofs.Finiteness.BlockModelProP.Main
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.BlockStagewiseFiniteness
open CategoryTheory MonoidalCategory IsLocalRing _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh

variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} (D : Num F) {S : F.Lev}
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  {y : Datum N (StageRingProduct R) S} {𝒜 : ℕ → Set (Pos D.K)}

theorem blockModelAt_of_isProP₂ (ok : y.Ok) (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤) {M : ℕ} (B : Blk N M D.K) (le : B.V ⊆ wild p _)
    {J : Subgroup (GA D.K M)} (hJ : IsCompactOpenSubgroupAt B.V J) (pp : IsProP p J) : BlkModelAt D y 𝒜 B J :=
  ArtinAllFieldsProofs.BlockModelProP.blockModelAt_of_isProP D ok h𝒜 B le hJ pp

end ArtinAllFieldsProofs.BlockStagewiseFiniteness
