import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Statement
import AnabelianGeometry.Foundations.Curves.Curves.FiniteFieldCounts.CanonicalDegreeCount
import AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.EffectiveInvariantDivisors
import AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.PicardIsomorphism
import AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.GeometricInstance

namespace PadicSections
namespace G
open B
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem exists_iterate_eq_self_of_finite_orbit₂ {X : Type} (e : X → X) (he : Function.Injective e) (y : X)
    (hfin : {z | ∃ m : ℕ, e^[m] y = z}.Finite) : ∃ n : ℕ, 0 < n ∧ e^[n] y = y := by
  have hni : ¬ Function.Injective (fun m : ℕ => e^[m] y) := by
    intro hinj
    apply Set.infinite_range_of_injective hinj
    refine hfin.subset ?_
    rintro _ ⟨m, rfl⟩
    exact ⟨m, rfl⟩
  simp only [Function.Injective, not_forall] at hni
  obtain ⟨a, b, hab, hne⟩ := hni
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨b - a, by omega, ?_⟩
    apply he.iterate a
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' h.le]
    exact hab.symm
  · refine ⟨a - b, by omega, ?_⟩
    apply he.iterate b
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' h.le]
    exact hab

end G
end PadicSections
