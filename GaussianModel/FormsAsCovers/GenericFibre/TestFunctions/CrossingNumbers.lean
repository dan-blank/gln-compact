import GaussianModel.FormsAsCovers.GenericFibre.TestFunctions.NearlyExactCohomology
import GaussianModel.FormsAsCovers.GenericFibre.TestFunctions.Defs
import GaussianModel.FormsAsCovers.GenericFibre.Band.OrdinaryCohomology

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.GenericFibreTheory.Test
open CategoryTheory Limits Filter Topology Finset RamanujanBound Rational Bands
open FormsAsCovers.Shear.Good (Short)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r} {g : G}
  {C : Type*} [Category C] [Abelian C] {T : Set G} {M N X Y : GrMod 𝒜 C} {b m n : ℕ} {L : ℝ} {t : GrMod 𝒜 C → ℝ}

attribute [local instance] Abelian.hasFiniteBiproducts

variable (T N) in
inductive Twisted : GrMod 𝒜 C → Prop
  | self : Twisted N
  | twist {M a} : Twisted M → a ∈ T → Twisted (M.twist a)

variable (T N) in
inductive Copies : ℕ → GrMod 𝒜 C → Prop
  | zero {M : GrMod 𝒜 C} : IsZero M → Copies 0 M
  | one {M : GrMod 𝒜 C} : Twisted T N M → Copies 1 M
  | sum {m n : ℕ} {X Y : GrMod 𝒜 C} : Copies m X → Copies n Y → Copies (m + n) (X ⊞ Y)
  | iso {n : ℕ} {X Y : GrMod 𝒜 C} : Copies n X → (Y ≅ X) → Copies n Y

theorem Copies.twist (h : Copies T N n M) {a} (mem : a ∈ T) : Copies T N n ((GrMod.twistF 𝒜 C a).obj M) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts (GrMod.twistF 𝒜 C a)
  induction h with
  | zero z => exact .zero (Functor.map_isZero _ z)
  | one h => exact .one (h.twist mem)
  | sum _ _ x y => exact (x.sum y).iso (Functor.mapBiprod ..)
  | iso _ e x => exact x.iso (Functor.mapIso _ e)

def finIso {D : Type*} [Category D] [Preadditive D] [HasFiniteBiproducts D] [HasBinaryBiproducts D] (f : Fin (m + 1) → D) : ⨁ f ≅ (⨁ fun i : Fin m => f i.succ) ⊞ f 0 :=
  ⟨biprod.lift (biproduct.lift (biproduct.π f ·.succ)) (biproduct.π f 0), biprod.desc (biproduct.desc (biproduct.ι f ·.succ)) (biproduct.ι f 0),
    by rw [← biproduct.total, Fin.sum_univ_succ, biprod.lift_desc, biproduct.lift_desc]; exact add_comm .., by
      refine biprod.hom_ext' _ _ (biproduct.hom_ext' _ _ fun i => ?_) ?_ <;> refine biprod.hom_ext _ _ (biproduct.hom_ext _ _ fun j => ?_) ?_ <;>
        simp [biproduct.ι_π, eq_comm (a := (0 : Fin _))]⟩

def count : Ordinary 𝒜 → (ℤ → ℕ) → ℤ → ℕ
  | [], n => n
  | x :: V, n => count V fun j => n (j + 1) * Fintype.card x.left.ι + n j * Fintype.card x.right.ι

def euler (V : Ordinary 𝒜) (o : ℤ) : ℝ := (-1) ^ o * altSum fun j => count V (Pi.single 0 1) j

theorem finite_count (V : Ordinary 𝒜) {n : ℤ → ℕ} (h : n.support.Finite) : (count V n).support.Finite := by
  induction V generalizing n with
  | nil => exact h
  | cons x V ih => exact ih (((h.preimage (add_left_injective 1).injOn).union h).subset fun j => by contrapose; simp +contextual)

variable [SemiLength C] {R : Type} [Ring R] [BigLength R] {U : C ⥤ ModuleCat.{0} R} [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  (hU : ∀ X, elen (U.obj X) = .ofReal (len X))
include hU

omit hU

variable (𝔸 g) in
def size (n : ℕ) (M : GrMod 𝒜 C) : ℝ := ∑ a ∈ Icc (-n : ℤ) n, len (M.obj (deg 𝔸 g a))

namespace IsRowTest
variable (h : IsRowTest 𝔸 g b L t)
include h

theorem copies (c : Copies T N n M) (e : ∀ M, Twisted T N M → t M = t N) : t M = n * t N ∧ (n = 0 → IsZero M) := by
  let := rowLength 𝔸 g C b
  induction c with
  | zero z => simp [h.wild.zero z, z]
  | one k => simp [e _ k]
  | sum _ _ x y => simp +contextual [h.sum, x.1, y.1, x.2, y.2, add_mul]
  | iso _ e x => exact ⟨(h.wild.congr e).trans x.1, fun z => (x.2 z).of_iso e⟩

include hU

end IsRowTest
end FormsAsCovers.GenericFibreTheory.Test
