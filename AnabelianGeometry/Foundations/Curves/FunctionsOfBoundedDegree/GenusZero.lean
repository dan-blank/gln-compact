import Mathlib
import AnabelianGeometry.Foundations.Curves.FunctionsOfBoundedDegree.SimpleDivisor
import AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.SeparatingFunction
import AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.PicardTorsionCount
import AnabelianGeometry.Foundations.Curves.LimitField.CoordinatewisePlaces
import AnabelianGeometry.Foundations.Curves.Poles.Part02
import AnabelianGeometry.Foundations.FundamentalGroups.HondaTateConverse.PicardDivisibility

noncomputable section

namespace PadicSections
namespace G
namespace SimplePoleDegree

open B Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem deg_simple (hk : IsAlgClosed k) (hF : IsFunField k F) (A B : HPlace k F) :
    HDiv.deg (Finsupp.single A (1:ℤ) - Finsupp.single B 1 : HDiv k F) = 0 := by
  haveI := hk
  rw [deg_eq_sum_of_isAlgClosed hF, Finsupp.sum_sub_index (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl, sub_self]

theorem mem_single (hu : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) {A B : HPlace k F} (hAB : A ≠ B)
    {f : F} (hf : IsDivOf k F f (Finsupp.single A 1 - Finsupp.single B 1)) :
    f ∈ LSp (Finsupp.single B (1:ℤ) : HDiv k F) := by
  have h := (OnePlaceRiemannRochSpace.mem_L_iff (K := k) B 1 f).2 ⟨fun W t ht hW => ?_, fun t ht => ?_⟩
  · simpa using h
  · exact (W.1.valuation_le_one_iff f).2 (((SimplePoleMembership.mem_simple hu hAB hf W).1).2 hW)
  · rw [hf B t ht]
    have e : ((Finsupp.single A (1:ℤ) - Finsupp.single B 1 : HDiv k F) B) = -1 := by
      simp [Finsupp.single_apply, hAB]
    rw [e]

end SimplePoleDegree
end G
end PadicSections
