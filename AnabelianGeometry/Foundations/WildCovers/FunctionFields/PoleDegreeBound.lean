import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma

universe u

namespace PadicSections
namespace Y

open PadicSections.B

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem deg_zero_divisor₂ : HDiv.deg (0 : HDiv k F) = 0 := (degHom k F).map_zero

theorem inL_of_le_of_inL₂ {A A' : HDiv k F} (h : A ≤ A') {f : F} (hf : InL A f) : InL A' f := by
  intro V t ht
  refine le_trans (hf V t ht) (zpow_le_zpow_right_of_le_one₀ ?_ (le_of_lt ht.1) ?_)
  · exact zero_lt_iff.2 (Voc_unif_ne_zero V ht)
  · exact neg_le_neg (h V)

theorem finrank_riemannRochSpace_le_deg_add_one (g : ℤ) (K : HDiv k F)
    (hfd : ∀ E : HDiv k F, FiniteDimensional k (LSp E))
    (hRR : ∀ E : HDiv k F,
      (Module.finrank k (LSp E) : ℤ) - Module.finrank k (LSp (K - E)) = HDiv.deg E + 1 - g)
    (hL0 : Module.finrank k (LSp (0 : HDiv k F)) = 1) (E : HDiv k F) {f : F} (hf0 : f ≠ 0)
    (hf : InL E f) : (Module.finrank k (LSp E) : ℤ) ≤ HDiv.deg E + 1 := by
  have h0 := hRR 0
  rw [hL0, sub_zero, deg_zero_divisor₂] at h0
  have hE := hRR E
  have hmap : ∀ a ∈ LSp (K - E), (LinearMap.mulLeft k f) a ∈ LSp K := by
    intro a ha
    rw [PadicSections.V.CPMove_mem] at ha ⊢
    have := PadicSections.V.CPMove_mul_mem hf ha
    rwa [sub_add_cancel] at this
  let φ := (LinearMap.mulLeft k f).restrict hmap
  have hinj : Function.Injective φ := by
    intro a b hab
    have := congrArg Subtype.val hab
    simp only [φ, LinearMap.restrict_apply, LinearMap.mulLeft_apply] at this
    exact Subtype.ext (mul_left_cancel₀ hf0 this)
  have := hfd K
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  have : (Module.finrank k (LSp (K - E)) : ℤ) ≤ Module.finrank k (LSp K) := by exact_mod_cast hle
  push_cast at h0
  linarith

end Y
end PadicSections
