import Mathlib
import AnabelianGeometry.Foundations.Families.DefinableFunctions.BasisOrders
import AnabelianGeometry.Foundations.Curves.UltraproductGenus.RiemannRochHypotheses

noncomputable section

namespace PadicSections
namespace G
namespace OnePlaceRiemannRochSpace

open B HR UltralimitFunctionField DefinableFunctionsPart1

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem single_smul (V : HPlace K F) (o : ℤ) :
    (o • Finsupp.single V (1 : ℤ) : HDiv K F) = Finsupp.single V o := by
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

theorem mem_L_iff (V : HPlace K F) (o : ℤ) (f : F) :
    f ∈ LSp (o • Finsupp.single V (1 : ℤ) : HDiv K F) ↔
      (∀ W t, IsUnif W t → W ≠ V → W.1.valuation f ≤ 1) ∧
        ∀ t, IsUnif V t → V.1.valuation f ≤ V.1.valuation t ^ (-o) := by
  classical
  rw [single_smul, mem_riemannRochSpace_iff_inL₃]
  constructor
  · intro h
    refine ⟨fun W t ht hW => ?_, fun t ht => ?_⟩
    · have := h W t ht
      rwa [Finsupp.single_apply, if_neg (Ne.symm hW), neg_zero, zpow_zero] at this
    · have := h V t ht
      rwa [Finsupp.single_apply, if_pos rfl] at this
  · rintro ⟨h1, h2⟩ W t ht
    by_cases hW : W = V
    · subst hW; rw [Finsupp.single_apply, if_pos rfl]; exact h2 t ht
    · rw [Finsupp.single_apply, if_neg (Ne.symm hW), neg_zero, zpow_zero]; exact h1 W t ht hW

theorem const_of_noPole (hK : IsAlgClosed K) (hF : IsFunField K F) {f : F}
    (h : ∀ W : HPlace K F, W.1.valuation f ≤ 1) : ∃ c : K, f = algebraMap K F c := by
  have := hK
  obtain ⟨-, -, -, hL0, -, -, -⟩ := PadicSections.V.CBaseT_base K F hF
  by_cases ha : IsAlgebraic K f
  · obtain ⟨c, hc⟩ := hF.2.2 f ha; exact ⟨c, hc.symm⟩
  · obtain ⟨W, hW⟩ := exists_pole_of_not_isAlgebraic hL0 ha
    exact absurd (h W) (not_le.2 hW)

theorem le_one_iff {W : HPlace K F} {t : F} (ht : IsUnif W t) (e : ℤ) :
    W.1.valuation t ^ e ≤ 1 ↔ 0 ≤ e := by
  have := zpow_le_iff ht (a := e) (b := 0)
  rwa [zpow_zero] at this

theorem ordIs_of_mem (hK : IsAlgClosed K) (hF : IsFunField K F) {V : HPlace K F} {o : ℤ} {f : F}
    (h1 : f ∈ LSp (o • Finsupp.single V (1 : ℤ) : HDiv K F))
    (h2 : f ∉ LSp ((o - 1) • Finsupp.single V (1 : ℤ) : HDiv K F)) : OrdIs V f (-o) := by
  have := hK
  obtain ⟨-, hu, hdiv, -, -, -, -⟩ := PadicSections.V.CBaseT_base K F hF
  have hf0 : f ≠ 0 := by rintro rfl; exact h2 (Submodule.zero_mem _)
  obtain ⟨E, hE⟩ := hdiv f hf0
  obtain ⟨t, ht⟩ := hu V
  rw [ordIs_iff ht]
  rw [mem_L_iff] at h1 h2
  have hV := h1.2 t ht
  rw [hE V t ht, zpow_le_iff ht] at hV
  have hEV : E V = -o := by
    by_contra hne
    apply h2
    refine ⟨h1.1, fun t' ht' => ?_⟩
    rw [hE V t' ht', zpow_le_iff ht']; omega
  rw [hE V t ht, hEV]

theorem linInd {V : HPlace K F} {t : F} (ht : IsUnif V t) {M : ℕ} (w : Fin M → F) (d : Fin M → ℤ)
    (hd : Function.Injective d) (hw : ∀ j, V.1.valuation (w j) = V.1.valuation t ^ d j) :
    LinearIndependent K w := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  obtain ⟨j, hj⟩ := hne
  obtain ⟨j₀, hj₀, hmin⟩ :=
    (Finset.univ.filter (fun j => c j ≠ 0)).exists_min_image d ⟨j, by simp [hj]⟩
  have hj₀' : c j₀ ≠ 0 := by simpa using hj₀
  have := val_sum_min ht w d hd hw c j₀ hj₀' (fun j hj => hmin j (by simp [hj]))
  rw [hc, map_zero] at this
  exact zpow_ne_zero _ (B.Voc_unif_ne_zero V ht) this.symm

end OnePlaceRiemannRochSpace
end G
end PadicSections
