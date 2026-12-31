import AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.IntermediateStatements

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.GeneratorsAssembly
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Polynomial

theorem as_gen (hA : GeneratedByInertiaElements ℂ) (hSt : St_Cut) (hD : Desc_Cut) (hF : Fin_Cut) (hR : Rec_Cut) (hL : Lim_Cut) :
    PuncturedCurveGeneratorBound := by
  intro k _ _ _ M _ A hfd _ htw Ω _ _ _ F _ _ _ _ _ _ π S hk hS hπ hsur hker
  obtain ⟨P, hP⟩ := hS
  obtain ⟨A', h1, h2, hg, hinf⟩ := hR k M P
  refine hL F _ fun Q _ _ φ hφ hφs => ?_
  have hlc : IsLocallyConstant (φ.comp π) := hφ.comp_continuous hπ
  have hs : Function.Surjective (φ.comp π) := hφs.comp hsur
  have hin : ∀ (V : Place k M) (O : ValuationSubring Ω) (δ : Ω ≃ₐ[M] Ω), V ∉ S → CurveSurfaceGroup.Ine V O δ →
      (φ.comp π) δ = 1 := by
    intro V O δ hV hδ
    have : π δ = 1 := hker δ fun N _ _ hN => hN V O δ hV hδ
    simp [this]
  rw [← hg]
  obtain ⟨L, i1, i2, i3, i4, i5, i6, i7, i8, i9, ψ, hψ, hψ1⟩ :=
    @hD k _ _ _ M _ A' h1 _ h2 Ω _ _ _ Q _ _ (φ.comp π) S hlc hs hin
  exact @hF k _ _ _ M _ A' h1 _ h2 L i1 i2 i3 i4 i5 i6 i7 i8 i9 Q _ ψ S (hSt hA k hk) ⟨P, hP⟩
    (fun V hV => by rw [hinf V hV]; exact hP) hψ hψ1

end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.GeneratorsAssembly
