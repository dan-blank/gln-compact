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

section

variable {A A' : Type*} [Category A] [Abelian A] [HasDerivedCategory A] [Category A'] [Abelian A'] {X Y Z : DerivedCategory A} {m n : ℤ}

def Sees (Φ : DerivedCategory A ⥤ A') (m n : ℤ) : Prop :=
  Φ.IsHomological ∧ ∀ X, (∀ k, m ≤ k → k ≤ n → IsZero ((homologyFunctor A k).obj X)) → IsZero (Φ.obj X)

def homologyShift (X : DerivedCategory A) (n k : ℤ) : (homologyFunctor A k).obj (X⟦n⟧) ≅ (homologyFunctor A (n + k)).obj X :=
  ((homologyFunctor A 0).shiftIso n k _ rfl).app X

variable {Φ : DerivedCategory A ⥤ A'} {T : Triangle (DerivedCategory A)}

theorem Sees.left (s : Sees Φ m n) (t : T ∈ distTriang _) (h : ∀ k, m - 1 ≤ k → k ≤ n → IsZero ((homologyFunctor A k).obj T.obj₃)) : IsIso (Φ.map T.mor₁) := by
  have := s.1
  have : Epi (Φ.map T.mor₁) := (Φ.map_distinguished_exact _ t).epi_f ((s.2 _ fun k _ => h k (by omega)).eq_of_tgt ..)
  have : Mono (Φ.map T.mor₁) := (Φ.map_distinguished_exact _ (inv_rot_of_distTriang _ t)).mono_g
    ((s.2 _ fun k _ _ => (h _ (by omega) (by omega)).of_iso (homologyShift T.obj₃ (-1) k)).eq_of_src ..)
  exact isIso_of_mono_of_epi _

theorem Sees.right (s : Sees Φ m n) (t : T ∈ distTriang _) (h : ∀ k, m ≤ k → k ≤ n + 1 → IsZero ((homologyFunctor A k).obj T.obj₁)) : IsIso (Φ.map T.mor₂) :=
  s.left (rot_of_distTriang _ t) fun k _ _ => (h _ (by omega) (by omega)).of_iso (homologyShift T.obj₁ 1 k)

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
