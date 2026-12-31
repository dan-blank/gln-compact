import Mathlib
import AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.ConstantFunctions
import AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.RiemannRoch
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import AnabelianGeometry.Foundations.Curves.Curves.WeilReciprocity.Basic

noncomputable section

namespace PadicSections
namespace G
namespace RiemannRochInterpolation

open B V

variable {kb F : Type} [Field kb] [Field F] [Algebra kb F]

theorem deg_add (A C : HDiv kb F) : HDiv.deg (A + C) = HDiv.deg A + HDiv.deg C := by
  unfold HDiv.deg
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

theorem deg_neg (A : HDiv kb F) : HDiv.deg (-A) = -HDiv.deg A := by
  have h := deg_add A (-A)
  rw [add_neg_cancel] at h
  have h0 : HDiv.deg (0 : HDiv kb F) = 0 := by simp [HDiv.deg]
  linarith

theorem deg_sub (A C : HDiv kb F) : HDiv.deg (A - C) = HDiv.deg A - HDiv.deg C := by
  rw [sub_eq_add_neg, deg_add, deg_neg]; ring

theorem deg_single (V : HPlace kb F) (m : ℤ) : HDiv.deg (Finsupp.single V m) = m * V.deg := by
  unfold HDiv.deg; simp

theorem deg_nonneg (hdeg : ∀ V : HPlace kb F, V.deg = 1) {X : HDiv kb F} (hX : 0 ≤ X) :
    0 ≤ HDiv.deg X := by
  unfold HDiv.deg Finsupp.sum
  exact Finset.sum_nonneg fun V _ => by
    show 0 ≤ X V * (V.deg : ℤ); rw [hdeg V]; simpa using hX V

theorem inL_mono {X Y : HDiv kb F} (hXY : X ≤ Y) {f : F} (hf : InL X f) : InL Y f := by
  intro V t ht
  exact (hf V t ht).trans ((ResidueValueDivisor.zpow_unif_le_iff ht _ _).2 (by simpa using hXY V))

variable [IsAlgClosed kb]

theorem eq_zero_of_inL_of_deg_neg₂ (hF : IsFunField kb F) {X : HDiv kb F} (hX : HDiv.deg X < 0) {f : F}
    (hf : InL X f) : f = 0 := by
  obtain ⟨-, hu, hdiv, -, -, hdeg, -⟩ := CBaseT_base kb F hF
  by_contra h0
  obtain ⟨D, hD⟩ := hdiv f h0
  have hp : HDiv.deg D = 0 := principal_degree_zero_of_riemannRoch CBaseT_base K.riemannRoch_by_repartitions kb F hF D ⟨f, h0, hD⟩
  have hle := (ResidueValueDivisor.inL_iff_neg_le_of_isDivOf hu hD X).1 hf
  have : 0 ≤ HDiv.deg (D + X) := deg_nonneg hdeg fun V => by
    have := hle V; simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply]; omega
  rw [deg_add] at this
  omega

theorem finrank_zero (hF : IsFunField kb F) {X : HDiv kb F} (hX : HDiv.deg X < 0) :
    Module.finrank kb (LSp X) = 0 := by
  have : LSp X = ⊥ := by
    rw [eq_bot_iff]
    intro f hf
    rw [Submodule.mem_bot]
    exact eq_zero_of_inL_of_deg_neg₂ hF hX ((K.mem_riemannRochSpace_iff_inL₇ X f).1 hf)
  rw [this, finrank_bot]

theorem canon (hF : IsFunField kb F) {g : ℕ} (hg : IsGenus kb F g) :
    ∃ Kc : HDiv kb F, HDiv.deg Kc = 2 * (g : ℤ) - 2 ∧ ∀ D : HDiv kb F,
      (Module.finrank kb (LSp D) : ℤ) - Module.finrank kb (LSp (Kc - D)) = HDiv.deg D + 1 - g := by
  obtain ⟨Kc, hK⟩ := K.riemannRoch_by_repartitions kb F hF g hg
  obtain ⟨-, -, -, hL0, -, -, -⟩ := CBaseT_base kb F hF
  have h0 := hK 0
  have h1 := hK Kc
  rw [sub_zero] at h0
  rw [sub_self] at h1
  have hd0 : HDiv.deg (0 : HDiv kb F) = 0 := by simp [HDiv.deg]
  rw [hL0, hd0] at h0
  rw [hL0] at h1
  exact ⟨Kc, by push_cast at h0 h1 ⊢; linarith, hK⟩

theorem riemannRoch_of_two_mul_genus_sub_two_lt_deg (hF : IsFunField kb F) {g : ℕ} (hg : IsGenus kb F g) {X : HDiv kb F}
    (hX : 2 * (g : ℤ) - 2 < HDiv.deg X) :
    (Module.finrank kb (LSp X) : ℤ) = HDiv.deg X + 1 - g := by
  obtain ⟨Kc, hKd, hK⟩ := canon hF hg
  have h := hK X
  rw [finrank_zero hF (X := Kc - X) (by rw [deg_sub]; linarith), Nat.cast_zero, sub_zero] at h
  exact h

def degHom : HDiv kb F →+ ℤ where
  toFun := HDiv.deg
  map_zero' := by simp [HDiv.deg]
  map_add' := deg_add

theorem riemannRochSpace_mono {X Y : HDiv kb F} (h : X ≤ Y) : LSp X ≤ LSp Y := by
  intro f hf
  rw [K.mem_riemannRochSpace_iff_inL₇] at hf ⊢
  exact inL_mono h hf

end RiemannRochInterpolation
end G
end PadicSections
