import Reciprocity.FontaineMazur.Automorphy.EllipticTwists.IndependentCurves
import Reciprocity.FontaineMazur.Automorphy.EllipticTwists.InnerProductLimit

noncomputable section

open NumberField Filter
open scoped ComplexConjugate

namespace FontaineMazurTheory.Automorphy.EllipticTwists

open Completion Completion.Descent Character Character.Euler

variable {F : Type} [Field F] [NumberField F] {bad : Finset ℕ} {Y Z : Completion.System F} {W : WeierstrassCurve (𝓞 F)}

theorem card_degreeOne_le (p : ℕ) : {v ∈ primesAbove F {p} | residueDegree v = 1}.card ≤ Module.finrank ℚ F := by
  by_cases hp : p.Prime
  · have h : IsBounded 1 (fun _ : Place F => ({1} : Multiset ℂ)) := ⟨by simp, by simp⟩
    have := h.sumsLE p hp 1
    simpa [fieldSums_one] using this
  · rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun (v : Place F) (mem : v ∈ primesAbove F {p}) _ =>
      hp (mem_primesAbove_singleton.1 mem ▸ v.residueChar_prime))]
    exact Nat.zero_le _

variable (induction : RamanujanSelberg.C1 ℚ F) (change : RamanujanSelberg.BaseChangeExists ℚ F) (tensor : SolubleTowers.TensorProductWithTemperedFactor F) (modular : EllipticCurvesAreModular F)
include induction tensor modular

include change

end FontaineMazurTheory.Automorphy.EllipticTwists
