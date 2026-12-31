import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.GaloisAction
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismsPreserveDegree
import AnabelianGeometry.Foundations.CurvesGoodReduction.Tower.Defs
import AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.RiemannRochSpaces

noncomputable section

namespace PadicSections
namespace V

open B

section Lem
variable {K FK : Type} [Field K] [Field FK] [Algebra K FK]

theorem divisor_deg_add₁₉ (A B : HDiv K FK) : (A + B).deg = A.deg + B.deg :=
  map_add (degHom K FK) A B

theorem divisor_deg_sub₁₅ (A B : HDiv K FK) : (A - B).deg = A.deg - B.deg :=
  map_sub (degHom K FK) A B

theorem divisor_deg_neg₅ (A : HDiv K FK) : (-A).deg = -A.deg :=
  map_neg (degHom K FK) A

theorem divisor_deg_single₁₁ (P : HPlace K FK) (n : ℤ) :
    HDiv.deg (Finsupp.single P n : HDiv K FK) = n * (P.deg : ℤ) := by
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp)]

theorem divisor_deg_nonneg₂ {E : HDiv K FK} (hE : 0 ≤ E) : 0 ≤ E.deg := by
  unfold HDiv.deg
  exact Finset.sum_nonneg fun V _ => mul_nonneg (hE V) (Nat.cast_nonneg _)

theorem inL_mono₆ {A B : HDiv K FK} (hAB : A ≤ B) {f : FK} (hf : InL A f) : InL B f :=
  fun V t ht => (hf V t ht).trans ((valuation_uniformizer_zpow_le_iff₃ V ht _ _).2 (by have := hAB V; omega))

theorem riemannRochSpace_mono₉ {A B : HDiv K FK} (hAB : A ≤ B) : LSp A ≤ LSp B :=
  Submodule.span_mono fun _ hf => inL_mono₆ hAB hf

theorem finrank_riemannRochSpace_mono {g : ℤ} (hg : IsGenus K FK g) {A B : HDiv K FK} (hAB : A ≤ B) :
    Module.finrank K (LSp A) ≤ Module.finrank K (LSp B) := by
  haveI := (hg.1 B).1
  exact LinearMap.finrank_le_finrank_of_injective (f := Submodule.inclusion (riemannRochSpace_mono₉ hAB))
    (Submodule.inclusion_injective _)

theorem inL_sub_mul_of_isDivOf₄ {f x : FK} {D D' : HDiv K FK} (hf : IsDivOf K FK f D') (hx : InL D x) :
    InL (D - D') (f * x) := by
  intro V t ht
  rw [map_mul, hf V t ht]
  calc V.1.valuation t ^ D' V * V.1.valuation x
      ≤ V.1.valuation t ^ D' V * V.1.valuation t ^ (-(D V)) := by gcongr; exact hx V t ht
    _ = V.1.valuation t ^ (-((D - D') V)) := by
      rw [← zpow_add₀ (Voc_unif_ne_zero V ht)]
      congr 1
      simp only [Finsupp.coe_sub, Pi.sub_apply]
      ring

theorem isDivOf_inv₁₇ {f : FK} {D' : HDiv K FK} (hf : IsDivOf K FK f D') :
    IsDivOf K FK f⁻¹ (-D') := fun V t ht => by
  rw [map_inv₀, hf V t ht, Finsupp.neg_apply, zpow_neg]

def RiemannRochSpaceMulMap {f : FK} {D D' : HDiv K FK} (hf : IsDivOf K FK f D') :
    LSp D →ₗ[K] LSp (D - D') where
  toFun x := ⟨f * x, mem_of_InL (inL_sub_mul_of_isDivOf₄ hf (inL_of_mem_LSp₂ x.2))⟩
  map_add' x y := by ext; simp [mul_add]
  map_smul' c x := by ext; simp

theorem finrank_riemannRochSpace_le_sub_principal {f : FK} (hf0 : f ≠ 0) {D D' : HDiv K FK} (hf : IsDivOf K FK f D')
    (hfin : FiniteDimensional K (LSp (D - D'))) :
    Module.finrank K (LSp D) ≤ Module.finrank K (LSp (D - D')) := by
  refine LinearMap.finrank_le_finrank_of_injective (f := RiemannRochSpaceMulMap hf) ?_
  intro x y hxy
  have h := congrArg Subtype.val hxy
  simp only [RiemannRochSpaceMulMap, LinearMap.coe_mk, AddHom.coe_mk] at h
  exact Subtype.ext (mul_left_cancel₀ hf0 h)

theorem finrank_riemannRochSpace_eq_sub_principal {g : ℤ} (hg : IsGenus K FK g) {f : FK} (hf0 : f ≠ 0) (D : HDiv K FK)
    {D' : HDiv K FK} (hf : IsDivOf K FK f D') :
    Module.finrank K (LSp D) = Module.finrank K (LSp (D - D')) := by
  refine le_antisymm (finrank_riemannRochSpace_le_sub_principal hf0 hf (hg.1 _).1) ?_
  have h := finrank_riemannRochSpace_le_sub_principal (D := D - D') (inv_ne_zero hf0) (isDivOf_inv₁₇ hf)
    (by rw [sub_neg_eq_add, sub_add_cancel]; exact (hg.1 _).1)
  rwa [sub_neg_eq_add, sub_add_cancel] at h

theorem deg_eq_zero_of_isDivOf_of_isGenus {g : ℤ} (hg : IsGenus K FK g) {f : FK} (hf0 : f ≠ 0) {D' : HDiv K FK}
    (hf : IsDivOf K FK f D') : D'.deg = 0 := by
  obtain ⟨D₀, hD₀⟩ := hg.2
  have h1 := congrArg (Nat.cast : ℕ → ℤ) (finrank_riemannRochSpace_eq_sub_principal hg hf0 D₀ hf)
  have h2 := congrArg (Nat.cast : ℕ → ℤ)
    (finrank_riemannRochSpace_eq_sub_principal hg (inv_ne_zero hf0) D₀ (isDivOf_inv₁₇ hf))
  have l1 := (hg.1 (D₀ - D')).2
  have l2 := (hg.1 (D₀ - -D')).2
  rw [divisor_deg_sub₁₅] at l1
  rw [divisor_deg_sub₁₅, divisor_deg_neg₅] at l2
  omega

end Lem

end V
end PadicSections
