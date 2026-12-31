import Mathlib
import AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.PlaceBelow

noncomputable section

namespace PadicSections
namespace G
namespace ResidueFieldBelowCard

open B V IntegralClosureFractions IntegralClosureCenter

variable {F F' : Type} [Field F] [Field F'] [Algebra F F']

def incl (V : ValuationSubring F') : V.comap (algebraMap F F') →+* V :=
  ((algebraMap F F').comp (V.comap (algebraMap F F')).subtype).codRestrict V.toSubring
    (fun a => ValuationSubring.mem_comap.1 a.2)

@[simp] theorem incl_val (V : ValuationSubring F') (a : V.comap (algebraMap F F')) :
    ((incl V a : V) : F') = algebraMap F F' a := rfl

instance incl_local (V : ValuationSubring F') : IsLocalHom (incl (F := F) V) := by
  constructor
  intro a ha
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  have hb' : algebraMap F F' (a : F) * (b : F') = 1 := by
    have := congrArg (fun x : V => (x : F')) hb; simpa using this
  have ha0 : (a : F) ≠ 0 := by
    intro h; rw [h, map_zero, zero_mul] at hb'; exact zero_ne_one hb'
  have hinv : (a : F)⁻¹ ∈ V.comap (algebraMap F F') := by
    rw [ValuationSubring.mem_comap, map_inv₀, inv_eq_of_mul_eq_one_right hb']; exact b.2
  refine IsUnit.of_mul_eq_one (⟨_, hinv⟩ : V.comap (algebraMap F F')) ?_
  apply Subtype.ext; simp [ha0]

end ResidueFieldBelowCard
end G
end PadicSections
