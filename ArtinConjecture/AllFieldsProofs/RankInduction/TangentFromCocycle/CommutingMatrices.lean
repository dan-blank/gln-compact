import ArtinConjecture.AllFieldsProofs.RankInduction.DualNumberPoints.AlgebraPoints
import ArtinConjecture.AllFields.GaloisPoints.DualCocycles.AlgebraRepresentations
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TangentSolutionOfCocycle
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinSoluble ArtinAllFieldsProofs.PointsAsAlgebraElements Finset

section lift
open TrivSqZeroExt
variable {n : ℕ} {R : Type} [CommRing R] {G : Type} [Group G]

def fs : DualNumber R →+* R := TrivSqZeroExt.fstHom R R R
def il : R →+* DualNumber R := TrivSqZeroExt.inlHom R R

@[simp] theorem fs_apply (x : DualNumber R) : fs x = x.fst := rfl
@[simp] theorem il_apply_eq_inl (x : R) : il x = TrivSqZeroExt.inl x := rfl

theorem dualElement_zero_eq_map (a : MatrixVectorAlgebra n R) : MatrixVectorAlgebra.du a 0 = a.map (il : R →+* DualNumber R) := by
  ext <;> simp

variable (a : G → MatrixVectorAlgebra n R) (c : G → MatrixVectorAlgebra n R)

def lift (g : G) : MatrixVectorAlgebra n (DualNumber R) := MatrixVectorAlgebra.du (a g) (c g * a g)

variable {a c} (hone : a 1 = 1) (hmul : ∀ g h, a (g * h) = a g * a h)
  (hc : ∀ g h, c (g * h) = c g + a g * c h * Ring.inverse (a g))
include hone hc

include hmul

end lift

end ArtinAllFieldsProofs.TangentSolutionOfCocycle
