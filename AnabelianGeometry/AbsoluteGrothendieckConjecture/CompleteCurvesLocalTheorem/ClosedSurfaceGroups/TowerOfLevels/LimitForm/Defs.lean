import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Notation
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Tower

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Yy
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : Ctx p} {A : Arith X.toBase}

theorem yy_largeWeight (Φ : Ap A) (t : ℕ) : ∀ l j, j ∉ Set.range (Φ.ι0 l) → t ≤ Φ.e t l j
  | 0, j, h => absurd ⟨j, rfl⟩ h
  | l + 1, j, h => by
    by_cases hj : j ∈ Set.range (Φ.s l).ι
    · obtain ⟨j', rfl⟩ := hj
      rw [Φ.eι]
      refine yy_largeWeight Φ t l j' fun ⟨b, hb⟩ => h ⟨b, ?_⟩
      change (Φ.s l).ι (Φ.ι0 l b) = _
      rw [hb]
    · exact Φ.big t l j hj

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Yy
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Yy
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isChow_map_galoisExtendCompletion₂ {X : Ctx p} {M : L0.Mod X} (z : Pt M) (δ : ℕ) (Ch : BigradedPolynomial p (M.d + 1)) (hC : IsChow p z δ Ch)
    (σ : padicAbsGaloisGroup p) (γ : z.G.CC ≃+* z.G.CC) (h1 : ∀ a, γ (z.G.io a) = z.G.io (σ • a)) (h2 : ∀ j, γ (z.G.θ j) = z.G.θ j)
    (h3 : ∀ y, z.IsVisiblePoint₂ y → z.IsVisiblePoint₂ fun j => γ (y j)) (h4 : ∀ y, z.IsVisiblePoint₂ y → z.IsVisiblePoint₂ fun j => γ.symm (y j)) :
    IsChow p z δ (MvPolynomial.map (galoisExtendCompletion σ) Ch) := by
  obtain ⟨hB, hN, c, y, hc, hv, hu, heq⟩ := hC
  refine ⟨fun d hd => hB ?_, fun f hf => ?_, γ c, fun i j => γ (y i j), by simpa using hc, fun i => h3 _ (hv i),
    fun y' hy' => ?_, ?_⟩
  · rw [MvPolynomial.coeff_map] at hd
    exact fun h => hd (by rw [h, map_zero])
  · have h := map_dvd (MvPolynomial.map (galoisExtendCompletion σ⁻¹)) hf
    rw [map_galoisExtendCompletion_map_inv _ _ (inv_mul_cancel σ), MvPolynomial.map_rename] at h
    have h5 := (hN _ h).map (MvPolynomial.map (galoisExtendCompletion σ))
    rwa [map_galoisExtendCompletion_map_inv _ _ (mul_inv_cancel σ)] at h5
  · refine (existsUnique_congr fun i => ⟨?_, ?_⟩).1 (hu _ (h4 _ hy'))
    · rintro ⟨la, h⟩
      refine ⟨γ la, funext fun j => ?_⟩
      have h5 : γ.symm (y' j) = la * y i j := congrFun h j
      change y' j = γ la * γ (y i j)
      rw [← map_mul, ← h5, RingEquiv.apply_symm_apply]
    · rintro ⟨la, h⟩
      refine ⟨γ.symm la, funext fun j => ?_⟩
      have h5 : y' j = la * γ (y i j) := congrFun h j
      change γ.symm (y' j) = γ.symm la * y i j
      rw [h5, map_mul, RingEquiv.symm_apply_apply]
  · have h := chAt_map_semilinear (galoisExtendCompletion σ) (γ : z.G.CC →+* z.G.CC) h1 Ch z.G.θ
    simp only [RingEquiv.coe_toRingHom, h2] at h
    rw [show polynomialInSecondVariables p (MvPolynomial.map (galoisExtendCompletion σ) Ch) z.G.θ = _ from h, heq]
    simp [linProd, map_prod, map_sum]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Yy
end
