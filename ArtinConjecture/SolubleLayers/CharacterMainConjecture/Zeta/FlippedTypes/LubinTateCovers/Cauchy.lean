import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.Defs
import ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.FractionsCauchyFormula
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Residues.Torus
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.Statement
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.ShnirelmanIntegralSample
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.Subcover
import ArtinConjecture.SolubleLayers.PadicPeriods.Residues.ResidueSum
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison
open Rec Filter Topology Function
set_option linter.unusedSectionVars false
variable {p f : ℕ} [Fact p.Prime] {K₀ κ : Type} [NormedField K₀] [NormedAlgebra ℚ_[p] K₀] [FiniteDimensional ℚ_[p] K₀]
  [Field κ] [Fintype κ] [CharP κ p] {Ω : Type} [NormedField Ω] [NormedAlgebra (PadicAlgCl p) Ω] {B : P.Boundary p Ω}
  {d : Type} [Fintype d] [DecidableEq d]
open P.Phase hiding Rad ppow
open P.LubinTateResidues
variable [IsUltrametricDist Ω] [CompleteSpace Ω] {U : Unr p f K₀} {L : P.Cover B f κ} {C : Rec.Cover p K₀ Unit} {n : ℕ} (D : Bridge U C L n) (h : ℕ)

namespace Bridge

variable (d) in
def Tor : Set (d → C.X) := {y | D.x ∘ y ∈ L.torus (rd L d h)}

variable (d) in
theorem isSampleSet_torus : LT.IsSampleSet (rd L d h) ((D.x ∘ ·) '' D.Tor d h) := by
  refine ⟨rad_rd, Set.image_preimage_subset .., fun {m ω} k => ?_⟩
  choose y e using fun i => D.pts (f * h - 1) (ω i) (by
    have k := Fintype.mem_piFinset.1 k i
    have : 0 < m := Nat.pos_of_ne_zero fun e => by simp [e] at k
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨m, this, (Polynomial.mem_nthRootsFinset this _).1 k⟩)
  have o := LT.pt_mem (L := L.toLT) (rad_rd (L := L) (h := h)) k
  have : D.x ∘ y = fun i => L.pt (rd L d h i * ω i) := funext fun i => L.c_inj ((e i).trans (o.1 i).symm)
  exact ⟨y, Set.mem_of_eq_of_mem (s := L.torus (rd L d h)) this o.2, this⟩

def up (F : (d → C.X) → ℂ_[p]) (x : d → L.X) : Ω := D.c (F (invFun D.x ∘ x))

@[simp] theorem up_x (F) (y : d → C.X) : D.up F (D.x ∘ y) = D.c (F y) := by rw [up, ← comp_assoc, invFun_comp D.inj]; rfl

def A (S : Set d) : Subring ((d → C.X) → ℂ_[p]) where
  carrier := {F | L.IsLaurentAnalyticOn (B.teich n) S ((D.x ∘ ·) '' D.Tor d h) (D.up F)}
  zero_mem' := (LT.IsLaurentAnalyticOn.const 0).congr fun _ _ => D.c.map_zero
  one_mem' := (LT.IsLaurentAnalyticOn.const 1).congr fun _ _ => D.c.map_one
  add_mem' a b := (LT.IsLaurentAnalyticOn.add a b).congr fun _ _ => D.c.map_add ..
  mul_mem' a b := (LT.IsLaurentAnalyticOn.mul (D.isSampleSet_torus d h).dom a b).congr fun _ _ => D.c.map_mul ..
  neg_mem' a := ((LT.IsLaurentAnalyticOn.const 0).sub (D.isSampleSet_torus d h).dom a).congr fun _ _ => by simp [up]

variable {D h} {α : M p d} {F G g : (d → C.X) → ℂ_[p]} {S : Set d}

variable (D h)

end Bridge

end ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison
