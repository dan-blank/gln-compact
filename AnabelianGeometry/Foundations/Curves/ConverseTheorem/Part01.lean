import Mathlib
import AnabelianGeometry.Foundations.Curves.ConverseTheorem.SUnits
import AnabelianGeometry.Foundations.FundamentalGroups.HondaTateConverse.OrderAndResidue
import AnabelianGeometry.Foundations.FunctionFields.Genus.FiniteDimension

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace SUnitFiniteGeneration

open B CapD

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def usub (S : Set (ValuationSubring K)) : Subgroup Kˣ where
  carrier := {z | SUnit (ka := ka) S (z : K)}
  one_mem' := ⟨one_ne_zero, fun V _ _ => ⟨V.one_mem, by simpa using V.one_mem⟩⟩
  mul_mem' := fun {a b} ha hb => ⟨(a * b).ne_zero, fun V hV hS => by
    refine ⟨?_, ?_⟩
    · rw [Units.val_mul]; exact V.mul_mem _ _ (ha.2 V hV hS).1 (hb.2 V hV hS).1
    · rw [Units.val_mul, mul_inv]; exact V.mul_mem _ _ (ha.2 V hV hS).2 (hb.2 V hV hS).2⟩
  inv_mem' := fun {a} ha => ⟨a⁻¹.ne_zero, fun V hV hS => by
    rw [Units.val_inv_eq_inv_val, inv_inv]
    exact ⟨(ha.2 V hV hS).2, (ha.2 V hV hS).1⟩⟩

theorem unif_ex (hF : IsFunField ka K) (P : HPlace ka K) : ∃ t : K, IsUnif P t := by
  obtain ⟨⟨t, ht, -⟩, -⟩ := PadicSections.H.placesDiscreteFiniteDegree_holds ka K hF P
  exact ⟨t, ht⟩

theorem const_mem {S : Set (ValuationSubring K)} (c : kaˣ) :
    Units.map (algebraMap ka K : ka →* K) c ∈ usub (ka := ka) S := by
  refine ⟨Units.ne_zero _, fun V hV _ => ⟨?_, ?_⟩⟩
  · exact hV.2 _
  · have : ((Units.map (algebraMap ka K : ka →* K) c : Kˣ) : K)⁻¹ = algebraMap ka K (c : ka)⁻¹ := by
      simp [map_inv₀]
    rw [this]; exact hV.2 _


end SUnitFiniteGeneration

open CapD

end G
end PadicSections
