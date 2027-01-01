import Mathlib
import ForMathlib.Compatibility.MemLp
noncomputable section
namespace ArtinSoluble.R.Higman
open TensorProduct Function
attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex
variable {A H M K Q V : Type} [CommRing A] [Group H] [AddCommGroup M] [Module A M] [AddCommGroup K] [Module A K]
  [AddCommGroup Q] [Module A Q] [AddCommGroup V] {p : ℕ} [Fact p.Prime] {N : Subgroup H} [N.Normal] [N.FiniteIndex]
  {ρ : Representation A H M} {ρK : Representation A H K} {ρQ : Representation A H Q}

theorem gen_inv (hM : ∀ x : M, p • x = 0) (hV : ∀ x : V, p • x = 0) (f : M →+ V) :
    ∃ g : V →+ M, ∀ x, f (g (f x)) = f x := by
  have := AddCommGroup.zmodModule hM; have := AddCommGroup.zmodModule hV
  let F := f.toZModLinearMap p
  obtain ⟨s, hs⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  obtain ⟨g, rfl⟩ := s.exists_extend
  exact ⟨g.toAddMonoidHom, fun x => congrArg Subtype.val (LinearMap.congr_fun hs ⟨f x, x, rfl⟩)⟩

variable (p ρ) in
def Null (x : M) : Prop := ∀ l : M →+ ZMod p, (∀ g y, l (ρ g y) = l y) → l x = 0

variable (ρ) in
def rep (E : Type) [AddCommGroup E] [Module A E] : Representation A H (M ⊗[A] E) where
  toFun g := (ρ g).rTensor E
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
@[simp] theorem rep_apply (E : Type) [AddCommGroup E] [Module A E] (g) : rep ρ E g = (ρ g).rTensor E := rfl

end ArtinSoluble.R.Higman
