import Mathlib
import AnabelianGeometry.Foundations.Curves.UltraproductGenus.PlaceDegree
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.RiemannRoch
import AnabelianGeometry.Foundations.Curves.DivisorNormalForm.BasePoints
import AnabelianGeometry.Foundations.WildCovers.FunctionFields.PoleDegreeBound
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma

noncomputable section
namespace PadicSections
namespace G
namespace UltralimitFunctionField
open PadicSections.B

theorem isGenus_unique₁₀ {K F : Type} [Field K] [Field F] [Algebra K F] {g g' : ℤ}
    (hg : IsGenus K F g) (hg' : IsGenus K F g') : g = g' := by
  obtain ⟨D, hD⟩ := hg.2
  obtain ⟨D', hD'⟩ := hg'.2
  have h1 := (hg'.1 D).2
  have h2 := (hg.1 D').2
  omega

theorem riemannRochLargeDegree_holds : RiemannRochDegreeGeTwoGenusSubOne := by
  intro K F _ _ _ hK hF g hg D hD
  haveI := hK
  obtain ⟨⟨g', hg'⟩, -, -, hL0, -, -, -⟩ := PadicSections.V.CBaseT_base K F hF
  have he : g = g' := isGenus_unique₁₀ hg hg'
  subst he
  obtain ⟨Kc, hKc⟩ := PadicSections.K.riemannRoch_by_repartitions K F hF g' hg'
  have h0 := hKc 0
  have hK1 := hKc Kc
  rw [hL0, sub_zero] at h0
  rw [sub_self, hL0] at hK1
  have hdeg0 : HDiv.deg (0 : HDiv K F) = 0 := PadicSections.Y.deg_zero_divisor₂
  have hsub : HDiv.deg (Kc - D) = HDiv.deg Kc - HDiv.deg D := (degHom K F).map_sub Kc D
  have hneg : (Kc - D).deg < 0 := by rw [hsub]; push_cast at *; omega
  have hz := PadicSections.G.riemannRochSpace_eq_bot_of_deg_neg hF hneg
  have hD' := hKc D
  rw [hz, finrank_bot] at hD'
  push_cast at *
  omega

end UltralimitFunctionField
end G
end PadicSections
