import Mathlib
import AnabelianGeometry.Foundations.Curves.CharTwoPointCount.FiberCount
import AnabelianGeometry.Foundations.Curves.CharTwoPointCount.AdditiveCharacter
import AnabelianGeometry.Foundations.Curves.CharTwoPointCount.CubeRootSum
import AnabelianGeometry.Foundations.Curves.CharTwoPointCount.Sums
import AnabelianGeometry.Foundations.FieldTheory.CharacterSums.Recurrence
import AnabelianGeometry.Foundations.FieldTheory.CharacterSums.EulerProduct
import AnabelianGeometry.Foundations.LFunctions.EffectiveDivisorSums.Shift

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace KloostermanFixedPointSum

lemma sum_multiplicative_zmod_two {R : Type} [AddCommMonoid R] (g : ZMod 2 → R) :
    ∑ b : Multiplicative (ZMod 2), g (Multiplicative.toAdd b) = g 0 + g 1 := by
  rw [Fintype.sum_equiv Multiplicative.toAdd _ g (fun _ => rfl)]
  exact Fin.sum_univ_two g

variable {F : Type} [Field F] [Fintype F] [CharP F 2]

lemma nm_zero (m : ℕ) (hm : 1 ≤ m) : FrobeniusOrbitNorm F m 0 = 0 := by
  unfold FrobeniusOrbitNorm
  exact Finset.prod_eq_zero (i := 0) (by simp; omega) (by simp)

omit [CharP F 2] in
lemma down_zero : PreimageInBaseField (0 : AlgebraicClosure F) = 0 := by
  have := BaseFieldPreimage.down_map (F := F) 0
  rwa [map_zero] at this

open Classical in
lemma inner (hq : Fintype.card F = 64) {ψ χ : F → AlgebraicClosure ℚ} (hψ : IsTraceAddChar 2 ψ)
    (hχ : IsOrderTwentyOneChar χ) (a₀ : F) (m : ℕ) (hm : 1 ≤ m) (u : AlgebraicClosure F)
    (hu : u ^ (Fintype.card F ^ m) = u) :
    ∑ h : ShiftScaleGroup 2 F, KloostermanWeight χ h * (if u ≠ 0 ∧
      FrobeniusOrbitNorm F m u ^ 3 = algebraMap F _ ((h.2⁻¹ : Fˣ) : F) ^ 3 ∧
      algebraMap F _ (AdditiveCharTraceCharTwo.tr (PreimageInBaseField (FrobeniusOrbitTrace F m (u + algebraMap F _ (a₀ ^ 21) * u⁻¹)))) +
        ((Multiplicative.toAdd h.1).val : AlgebraicClosure F) = 0 then (1 : AlgebraicClosure ℚ) else 0) =
      3 * (ψ (PreimageInBaseField (FrobeniusOrbitTrace F m (u + algebraMap F _ (a₀ ^ 21) * u⁻¹))) *
        χ (PreimageInBaseField (FrobeniusOrbitNorm F m u))) := by
  haveI := KloostermanFixedCondY.charP_algebraicClosure_two (F := F)
  obtain ⟨c0, c1, cmul, -⟩ := id hχ
  by_cases hu0 : u = 0
  · subst hu0
    simp [nm_zero m hm, down_zero, c0]
  set v := PreimageInBaseField (FrobeniusOrbitTrace F m (u + algebraMap F _ (a₀ ^ 21) * u⁻¹))
  have hnm := BaseFieldPreimage.map_down _ (FrobeniusTraceNormPow.frobeniusOrbitNorm_pow_card_eq_self m u hu)
  set n := PreimageInBaseField (FrobeniusOrbitNorm F m u)
  have hn : n ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hnm
    unfold FrobeniusOrbitNorm at hnm
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hnm.symm
    exact hu0 (pow_eq_zero_iff (by positivity) |>.mp hi)
  have e : ∀ h : ShiftScaleGroup 2 F, KloostermanWeight χ h * (if u ≠ 0 ∧
      FrobeniusOrbitNorm F m u ^ 3 = algebraMap F _ ((h.2⁻¹ : Fˣ) : F) ^ 3 ∧
      algebraMap F _ (AdditiveCharTraceCharTwo.tr v) +
        ((Multiplicative.toAdd h.1).val : AlgebraicClosure F) = 0 then (1 : AlgebraicClosure ℚ) else 0) =
      ((-1) ^ (Multiplicative.toAdd h.1).val * (if algebraMap F _ (AdditiveCharTraceCharTwo.tr v) +
        ((Multiplicative.toAdd h.1).val : AlgebraicClosure F) = 0 then 1 else 0)) *
      (if n ^ 3 = ((h.2⁻¹ : Fˣ) : F) ^ 3 then χ ((h.2⁻¹ : Fˣ) : F) else 0) := by
    intro h
    have hiff : FrobeniusOrbitNorm F m u ^ 3 = algebraMap F _ ((h.2⁻¹ : Fˣ) : F) ^ 3 ↔
        n ^ 3 = ((h.2⁻¹ : Fˣ) : F) ^ 3 := by
      rw [← hnm, ← map_pow, ← map_pow]
      exact (algebraMap F (AlgebraicClosure F)).injective.eq_iff
    unfold KloostermanWeight
    by_cases h1 : n ^ 3 = ((h.2⁻¹ : Fˣ) : F) ^ 3 <;>
      by_cases h2 : algebraMap F (AlgebraicClosure F) (AdditiveCharTraceCharTwo.tr v) +
        ((Multiplicative.toAdd h.1).val : AlgebraicClosure F) = 0
    · rw [if_pos ⟨hu0, hiff.mpr h1, h2⟩, if_pos h2, if_pos h1]; ring
    · rw [if_neg (fun h => h2 h.2.2), if_neg h2]; ring
    · rw [if_neg (fun h => h1 (hiff.mp h.2.1)), if_neg h1]; ring
    · rw [if_neg (fun h => h1 (hiff.mp h.2.1)), if_neg h1]; ring
  rw [Finset.sum_congr rfl (fun h _ => e h), Fintype.sum_prod_type]
  dsimp only
  refine Eq.trans (Finset.sum_mul_sum Finset.univ Finset.univ
    (fun b : Multiplicative (ZMod 2) => (-1) ^ (Multiplicative.toAdd b).val *
      (if algebraMap F _ (AdditiveCharTraceCharTwo.tr v) + (((Multiplicative.toAdd b).val : ℕ) : AlgebraicClosure F) = 0
        then (1 : AlgebraicClosure ℚ) else 0))
    (fun y : Fˣ => if n ^ 3 = ((y⁻¹ : Fˣ) : F) ^ 3 then χ ((y⁻¹ : Fˣ) : F) else 0)).symm ?_
  rw [CubeFibreCharacterSum.sum_char_inv_cube_eq hq hχ n hn]
  rw [sum_multiplicative_zmod_two (fun b => (-1) ^ b.val * (if algebraMap F _ (AdditiveCharTraceCharTwo.tr v) +
        ((b.val : ℕ) : AlgebraicClosure F) = 0 then (1 : AlgebraicClosure ℚ) else 0))]
  rw [ArtinSchreierTraceKernel.psi_eq hq hψ v]
  have h2 : (2 : AlgebraicClosure F) = 0 := CharTwo.two_eq_zero
  rcases AdditiveCharTraceCharTwo.tr_01 hq v with ht | ht
  · rw [ht]
    simp [show (1 : ZMod 2).val = 1 from rfl]
  · rw [ht]
    have h11 : (1 : AlgebraicClosure F) + 1 = 0 := by linear_combination h2
    simp [show (1 : ZMod 2).val = 1 from rfl, h11]

end KloostermanFixedPointSum

end G
end PadicSections
