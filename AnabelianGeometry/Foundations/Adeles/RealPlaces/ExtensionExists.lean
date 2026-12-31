import Mathlib
import AnabelianGeometry.Foundations.Statements.Automorphic.RayCharacter
import AnabelianGeometry.Foundations.PadicHodgeTheory.HodgeTate.RepresentationFromTrace
import AnabelianGeometry.Foundations.ClassFieldTheory.PrimeExponent.SplitPlaces
import AnabelianGeometry.Foundations.Statements.ArtinSchreierPicard.PicardMap
noncomputable section
open Classical NumberField TensorProduct
namespace PadicSections.G.HilbertFormsSmallSlope
open PadicSections.G.HilbertFormsHodgeTate hiding G1 IsSmallSlopeEigenform HeckeSemisimplicity
open QuaternionEmbeddingHasseTheta (FiniteAdeles₁₀ IntegralFiniteAdeles₇ ih)
open CuspFormModules (AdelicGLTwo₃ Au mk an lo IsRayCharacter₂)
open CompatibleSystemConstruction (FinitePrime₆ od)

namespace ExtensionExists₂

theorem exists_monoidHom_extend_of_divisible {G K : Type} [CommGroup G] [CommGroup K] (hK : ∀ (x : K) (n : ℕ), 0 < n → ∃ y, y ^ n = x)
    (H : Subgroup G) (f : H →* K) : ∃ e : G →* K, ∀ h : H, e h = f h := by
  let _ : DivisibleBy (Additive K) ℤ := divisibleByOfSMulRightSurj (Additive K) ℤ fun {n} hn x => by
    obtain ⟨y, hy⟩ := hK (Additive.toMul x) n.natAbs (Int.natAbs_pos.mpr hn)
    rcases Int.natAbs_eq n with h | h
    · refine ⟨Additive.ofMul y, ?_⟩
      change Additive.ofMul (y ^ n) = x
      rw [h, zpow_natCast, hy]; rfl
    · refine ⟨Additive.ofMul y⁻¹, ?_⟩
      change Additive.ofMul (y⁻¹ ^ n) = x
      rw [h, inv_zpow', neg_neg, zpow_natCast, hy]; rfl
  have hB : Module.Baer ℤ (Additive K) := Module.Baer.of_divisible (Additive K)
  obtain ⟨g, hg⟩ := hB.extension_property_addMonoidHom (MonoidHom.toAdditive H.subtype)
    (fun x y h => Subtype.val_injective h) (MonoidHom.toAdditive f)
  refine ⟨MonoidHom.toAdditive.symm g, fun h => ?_⟩
  have := DFunLike.congr_fun hg (Additive.ofMul h)
  exact congrArg Additive.toMul this

theorem factor {P Q K : Type} [CommGroup P] [CommGroup Q] [CommGroup K] (hK : ∀ (x : K) (n : ℕ), 0 < n → ∃ y, y ^ n = x)
    (φ : P →* Q) (c : P →* K) (hc : ∀ p, φ p = 1 → c p = 1) : ∃ f : Q →* K, ∀ p, f (φ p) = c p := by
  have hk : φ.ker ≤ c.ker := fun p hp => hc p hp
  let c' : φ.range →* K := (QuotientGroup.lift φ.ker c hk).comp (QuotientGroup.quotientKerEquivRange φ).symm.toMonoidHom
  obtain ⟨f, hf⟩ := exists_monoidHom_extend_of_divisible hK φ.range c'
  refine ⟨f, fun p => ?_⟩
  have e1 : (QuotientGroup.quotientKerEquivRange φ).symm ⟨φ p, p, rfl⟩ = (p : P ⧸ φ.ker) := by
    rw [MulEquiv.symm_apply_eq]; rfl
  rw [hf ⟨φ p, p, rfl⟩]
  simp only [c', MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply, e1, QuotientGroup.lift_mk]

end ExtensionExists₂
end PadicSections.G.HilbertFormsSmallSlope
