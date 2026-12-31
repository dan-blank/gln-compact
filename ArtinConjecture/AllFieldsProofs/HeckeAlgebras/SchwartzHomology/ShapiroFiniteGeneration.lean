import ArtinConjecture.AllFieldsProofs.PadicGroups.TriangularLevelData.Defs
import Mathlib.RepresentationTheory.Homological.GroupHomology.Shapiro
import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality

set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Pointwise TensorProduct Topology
open CategoryTheory
noncomputable section
namespace ArtinAllFieldsLemmas.ShapiroFiniteGeneration
open ArtinAllFieldsProofs.P3_11

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {O V M : Type} [CommRing O] [AddCommGroup V] [Module O V] [AddCommGroup M] [Module O M]
  (J : Subgroup G) (σ : Representation O J V) {Γ : Type} [Group Γ] (ι : Γ →* G) (g : G)

variable (M) in
def tensorLevelRepresentation : Representation O J (V ⊗[O] M) where
  toFun := SchwartzLifting.tensorCoeffAction J σ
  map_one' := by ext v m; simp [SchwartzLifting.tensorCoeffAction]
  map_mul' a b := by ext v m; simp [SchwartzLifting.tensorCoeffAction]

open Classical in
def bump (w : V ⊗[O] M) : G → V ⊗[O] M :=
  fun x => if h : g⁻¹ * x ∈ J then tensorLevelRepresentation M J σ (⟨_, h⟩ : J)⁻¹ w else 0

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] in
theorem bump_mul (w : V ⊗[O] M) (x : G) (j : J) :
    bump J σ g w (x * j) = SchwartzLifting.tensorCoeffAction J σ j⁻¹ (bump J σ g w x) := by
  unfold bump
  by_cases h : g⁻¹ * x ∈ J
  · have h' : g⁻¹ * (x * j) ∈ J := by rw [← mul_assoc]; exact J.mul_mem h j.2
    rw [dif_pos h, dif_pos h']
    have e : (⟨_, h'⟩ : J)⁻¹ = j⁻¹ * (⟨_, h⟩ : J)⁻¹ := by
      rw [← mul_inv_rev]; congr 1; exact Subtype.ext (mul_assoc _ _ _).symm
    rw [e, map_mul]
    rfl
  · have h' : g⁻¹ * (x * j) ∉ J := by
      rw [← mul_assoc]; exact fun hh => h (by simpa using J.mul_mem hh (J.inv_mem j.2))
    rw [dif_neg h, dif_neg h', map_zero]

theorem bump_mem (hK : IsCompact (J : Set G)) (w : V ⊗[O] M) : bump J σ g w ∈ SchwartzLifting.A M J σ := by
  refine ⟨HasCompactSupport.of_support_subset_isCompact (hK.smul g) fun x hx => ?_,
    bump_mul J σ g w⟩
  by_contra h
  refine hx ?_
  have : g⁻¹ * x ∉ J := fun hh => h ⟨g⁻¹ * x, hh, by simp⟩
  simp [bump, this]

variable (M) in
def bumpLinearMap (hK : IsCompact (J : Set G)) : V ⊗[O] M →ₗ[O] SchwartzLifting.A M J σ where
  toFun w := ⟨bump J σ g w, bump_mem J σ g hK w⟩
  map_add' a b := Subtype.ext (funext fun x => by
    by_cases h : g⁻¹ * x ∈ J <;> simp [bump, h])
  map_smul' c a := Subtype.ext (funext fun x => by
    by_cases h : g⁻¹ * x ∈ J <;> simp [bump, h])

end ArtinAllFieldsLemmas.ShapiroFiniteGeneration
