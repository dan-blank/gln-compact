import GaussianModel.FormsAsCovers.NearClass.InverseImage.Derived
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

noncomputable section

namespace FormsAsCovers.Near.Inverse

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Serre Pretriangulated DerivedCategory

set_option backward.isDefEq.respectTransparency false

section

variable {C D : Type*} [Category C] [Category D] {F F' : C ⥤ D} (τ : F ⟶ F')

def agree : ObjectProperty C := fun X => IsIso (τ.app X)

instance : (agree τ).IsClosedUnderIsomorphisms := ⟨fun e => (NatTrans.isIso_app_iff_of_iso τ e).1⟩

theorem agree_tri [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated C] [Pretriangulated D]
    [F.CommShift ℤ] [F'.CommShift ℤ] [F.IsTriangulated] [F'.IsTriangulated] [NatTrans.CommShift τ ℤ] : (agree τ).IsTriangulated where
  exists_zero := ⟨_, isZero_zero _, (F.map_isZero (isZero_zero _)).isIso (F'.map_isZero (isZero_zero _)) _⟩
  isStableUnderShiftBy n := ⟨fun X (_ : IsIso _) => show IsIso _ by rw [NatTrans.app_shift]; infer_instance⟩
  toIsTriangulatedClosed₂ := .mk' fun T t => isIso₂_of_isIso₁₃ (Triangle.homMk (F.mapTriangle.obj T) (F'.mapTriangle.obj T) (τ.app _) (τ.app _) (τ.app _)
    (τ.naturality _) (τ.naturality _) (by simp [NatTrans.shift_app_comm])) (F.map_distinguished _ t) (F'.map_distinguished _ t)

end

attribute [local instance] HasDerivedCategory.standard

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {G' B' S' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G' → S'} [GradedRing 𝒜']
  {r r' : ℕ} (𝔸 : Axes 𝒜 r) {𝔸' : Axes 𝒜' r'} (R : Type) {R' : Type} [Ring R] [Ring R']

abbrev satAt (a : G) : ObjectProperty (GrD 𝒜 R) := agree (Functor.whiskerRight (𝔸.sat R).η (derivedGradedPart 𝒜 R a))

instance (a : G) : (satAt 𝔸 R a).IsTriangulated := agree_tri _

variable {𝔸 R} {a : G} {K : GradedComplex 𝒜 R}

variable {T : GrMod 𝒜 (ModuleCat.{0} R) ⥤ GrMod 𝒜' (ModuleCat.{0} R')} [T.Additive] [T.PreservesHomology] {b : G'}
  (good : ∀ i N, Inverts 𝔸.h (𝔸.x i) N → 𝔸'.Good (T.obj N) b)

include good

end FormsAsCovers.Near.Inverse
