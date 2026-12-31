import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma
import AnabelianGeometry.Foundations.Curves.Curves.LevelVectors.SimplePole

noncomputable section

universe u

namespace PadicSections
namespace K

open B V

section Gen

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem isGenus_unique₁₃ {g1 g2 : ℤ} (h1 : IsGenus k F g1) (h2 : IsGenus k F g2) : g1 = g2 := by
  obtain ⟨D1, hD1⟩ := h1.2
  obtain ⟨D2, hD2⟩ := h2.2
  have a := (h2.1 D1).2
  have b := (h1.1 D2).2
  omega

theorem nonneg_of_isDivOf_of_mem {f : F} {Df : HDiv k F} (hf : IsDivOf k F f Df) {V : HPlace k F} {t : F}
    (ht : IsUnif V t) (h : f ∈ V.1) : 0 ≤ Df V := by
  have h1 := (V.1.valuation_le_one_iff f).2 h
  rw [hf V t ht, ← zpow_zero (V.1.valuation t)] at h1
  exact (valuation_uniformizer_zpow_le_iff V ht _ _).1 h1

end Gen

theorem finrank_LSp_of_large_degree (hB : CurveBasicProperties.{u}) (hR : RiemannRochAlgClosed.{u}) {k F : Type u} [Field k] [IsAlgClosed k]
    [Field F] [Algebra k F] (hF : IsFunField k F) {g : ℤ} (hg : IsGenus k F g) (D : HDiv k F)
    (hD : 2 * g - 1 ≤ HDiv.deg D) :
    (Module.finrank k (LSp D) : ℤ) = HDiv.deg D + 1 - g := by
  obtain ⟨⟨g0, hg0⟩, -, -, hl0, -, -, -⟩ := hB k F hF
  have he : (g0 : ℤ) = g := isGenus_unique₁₃ hg0 hg
  obtain ⟨K, hK⟩ := hR k F hF g0 hg0
  have e0 := hK 0
  have eK := hK K
  rw [sub_zero, CPMove_deg_zero, hl0] at e0
  rw [sub_self, hl0] at eK
  have hvan : ∀ B : HDiv k F, HDiv.deg B < 0 → Module.finrank k (LSp B) = 0 := by
    intro B hB'
    have : LSp B = ⊥ := (Submodule.eq_bot_iff _).2 fun f hf =>
      CPMove_vanish hg0 hK hB' ((CPMove_mem _ _).1 hf)
    rw [this, finrank_bot]
  have eD := hK D
  rw [hvan (K - D) (by rw [CPMove_deg_sub]; omega)] at eD
  push_cast at eD
  omega

end K
end PadicSections
