import Mathlib
import AnabelianGeometry.Foundations.Curves.GoodReductionSpreading.SinglePoleFunctions
import AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristic
import AnabelianGeometry.Foundations.Valuations.GaussValuation.PolynomialValue

noncomputable section

namespace PadicSections.G.FunctionFieldLanglands

open PadicSections.B PadicSections.V PadicSections.K PadicSections.G.ReductionWithoutDefect PadicSections.G.ShafarevichCurves IsLocalRing Filter Polynomial

variable {E L : Type} [Field E] [Field L] [Algebra E L] {T : Finset L}

section
variable {Fb : Type} {u : ValuationSubring E} [Field Fb] [Algebra (ResidueField u) Fb]

theorem eq_reductionRing_iff_gauss_valuation {k E Fb : Type} [Field k] [IsAlgClosed k] [Field E] [Algebra k E]
    {u : ValuationSubring k} [Field Fb] [Algebra (ResidueField u) Fb] (G : GoodRed k u E Fb) (x : E)
    (hND : G.NoDefectBy x) (B : ValuationSubring E) : B = G.A ↔ (∀ c, algebraMap k E c ∈ B ↔ c ∈ u) ∧
      ∀ c ∈ u, B.valuation (x - algebraMap k E c) = 1 := by
  have hAx : ∀ c ∈ u, G.A.valuation (x - algebraMap k E c) = 1 := by
    intro c hc
    have h1 := PadicSections.V.valuation_eval_eq_one_of_isUnit_coeff u G x hND.1 hND.2.1 (X - C ⟨c, hc⟩) ⟨1, by simp⟩
    simpa using h1
  refine ⟨fun h => h ▸ ⟨G.int_iff, hAx⟩, fun ⟨hBu, hBx⟩ => ?_⟩
  refine PadicSections.V.uniqueExtension_holds k u E Fb G x hND B hBu (fun p hp => ?_)
  have hA := PadicSections.V.valuation_eval_eq_one_of_isUnit_coeff u G x hND.1 hND.2.1 p hp
  have hev : p.eval₂ ((algebraMap k E).comp (algebraMap u k)) x = aeval x (p.map (algebraMap u k)) := by
    rw [aeval_def, eval₂_map]
  rw [hev] at hA ⊢
  rw [GaussValuationEquality.val_eq u x B hBu hBx]
  rw [GaussValuationEquality.val_eq u x G.A G.int_iff hAx] at hA
  set c := GaussValuationEquality.gaussValueConstant u (p.map (algebraMap u k))
  have hc0 : c ≠ 0 := by intro h; rw [h, map_zero, map_zero] at hA; exact zero_ne_one hA
  have h1 : c ∈ u := (G.int_iff c).1 ((G.A.valuation_le_one_iff _).1 hA.le)
  have h2 : c⁻¹ ∈ u := (G.int_iff _).1 ((G.A.valuation_le_one_iff _).1 (by rw [map_inv₀, map_inv₀, hA, inv_one]))
  exact NoDefectTranscendence.val_one_of B (by simpa using hc0) ((hBu c).2 h1) (by rw [← map_inv₀]; exact (hBu _).2 h2)

end

end PadicSections.G.FunctionFieldLanglands
