import Mathlib
import AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.FrobeniusOrbits

noncomputable section

namespace PadicSections
namespace G
namespace ResidueFieldCardOnLine

open Polynomial HE ConstantResidueUnique ResidueMapToConstants

variable (p : ℕ) [Fact p.Prime]

section
variable (W : ValuationSubring (RatFuncZModClosure p)) {α : RatFuncZModClosure p} (hαk : α ∈ kF p)
  (hα : W.valuation (cX p - α) < 1)

def phi : W.comap (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)) →+* kF p :=
  (rW p W hαk hα).comp ((algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)).restrict
    (W.comap (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p))).toSubring W.toSubring (fun _ hx => hx))

instance phi_local : IsLocalHom (phi p W hαk hα) := by
  constructor
  intro x hx
  by_contra hnu
  have hinv : (x : RatFunc (ZMod p))⁻¹ ∉ W.comap (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)) := by
    intro hi
    apply hnu
    by_cases h0 : (x : RatFunc (ZMod p)) = 0
    · exact absurd hx (by
        have : x = 0 := Subtype.ext h0
        rw [this, map_zero]; exact not_isUnit_zero)
    · refine isUnit_iff_exists_inv.mpr ⟨⟨_, hi⟩, Subtype.ext ?_⟩
      show (x : RatFunc (ZMod p)) * (x : RatFunc (ZMod p))⁻¹ = 1
      exact mul_inv_cancel₀ h0
  have hlt : W.valuation (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p) x) < 1 := by
    rw [SplitPlaceFixedPolynomial.lt_one_iff]
    right
    rw [← map_inv₀]
    exact hinv
  have h0 : (phi p W hαk hα x : RatFuncZModClosure p) = 0 :=
    rW_eq_of_valuation_sub_lt_one p W hαk hα _ (kF p).zero_mem (by rw [sub_zero]; exact hlt)
  have : phi p W hαk hα x = 0 := Subtype.ext h0
  rw [this] at hx
  exact not_isUnit_zero hx

end

end ResidueFieldCardOnLine
end G
end PadicSections
