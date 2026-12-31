import Mathlib
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.TrivialIntersection

noncomputable section

namespace PadicSections
namespace G

open scoped BigOperators

namespace FiniteDegreeOnLGroup

variable {G : Type} [Group G] {M : Type} [AddCommGroup M]

theorem rep_zero {l : ℕ} [Fact l.Prime] (z : G) (hzl : z ^ l = 1) (f : G → ZMod l) (g : G) :
    IteratedRightDifference f (List.replicate l z) g = 0 := by
  let T : Module.End (ZMod l) (G → ZMod l) :=
    { toFun := fun f g => f (g * z), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hT : ∀ (n : ℕ) (f : G → ZMod l) (g : G), ((T ^ n) f) g = f (g * z ^ n) := by
    intro n; induction n with
    | zero => intro f g; simp
    | succ n ih =>
      intro f g
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ]
      show f (g * z ^ n * z) = _
      rw [mul_assoc]
  have hD : ∀ (n : ℕ) (f : G → ZMod l) (g : G),
      IteratedRightDifference f (List.replicate n z) g = (((T - 1) ^ n) f) g := by
    intro n; induction n with
    | zero => intro f g; rfl
    | succ n ih =>
      intro f g
      rw [List.replicate_succ, pow_succ', Module.End.mul_apply]
      show IteratedRightDifference f (List.replicate n z) (g * z) - IteratedRightDifference f (List.replicate n z) g = _
      rw [ih, ih]; rfl
  have hinj : Function.Injective (algebraMap (ZMod l) (Module.End (ZMod l) (G → ZMod l))) :=
    (algebraMap (ZMod l) (Module.End (ZMod l) (G → ZMod l))).injective
  have : CharP (Module.End (ZMod l) (G → ZMod l)) l := charP_of_injective_algebraMap hinj l
  rw [hD, sub_pow_char_of_commute l (Commute.one_right T), one_pow]
  show ((T ^ l) f) g - f g = 0
  rw [hT, hzl, mul_one, sub_self]

end FiniteDegreeOnLGroup

end G
end PadicSections
