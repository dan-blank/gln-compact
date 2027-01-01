import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement02
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.WeightDecomposition.GaloisAction

namespace AbsoluteGrothendieck.LevelTower.Yy
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem linProd_ne_zero₂ {Ω : Type} [Field Ω] {n δ : ℕ} (c : Ω) (y : Fin δ → Fin n → Ω) (hc : c ≠ 0)
    (hy : ∀ i, y i ≠ 0) : linProd c y ≠ 0 := by
  classical
  refine mul_ne_zero (by simpa using hc) (Finset.prod_ne_zero_iff.2 fun i _ h => hy i (funext fun j => ?_))
  have h2 := congrArg (MvPolynomial.coeff (Finsupp.single j 1)) h
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_zero] at h2
  simpa [Finsupp.single_eq_single_iff] using h2

theorem map_galoisExtendCompletion_map_inv (σ τ : padicAbsGaloisGroup p) (h : σ * τ = 1) {ι : Type} (f : MvPolynomial ι ℂ_[p]) :
    MvPolynomial.map (galoisExtendCompletion σ) (MvPolynomial.map (galoisExtendCompletion τ) f) = f := by
  ext d
  rw [CompatibilityTheory.MvPolynomial.coeff_map, CompatibilityTheory.MvPolynomial.coeff_map]
  change σ • τ • f.coeff d = _
  rw [← Dc.padicAbsGalois_mul_smul₂, h, Dc.padicAbsGalois_one_smul]

theorem chAt_map_semilinear {Ω Ω' : Type} [Field Ω] [Field Ω'] [Algebra ℂ_[p] Ω] [Algebra ℂ_[p] Ω'] {n : ℕ}
    (s : ℂ_[p] →+* ℂ_[p]) (γ : Ω →+* Ω') (h : ∀ a, γ (algebraMap ℂ_[p] Ω a) = algebraMap ℂ_[p] Ω' (s a))
    (P : BigradedPolynomial p n) (t : Fin n → Ω) :
    polynomialInSecondVariables p (MvPolynomial.map s P) (fun j => γ (t j)) = MvPolynomial.map γ (polynomialInSecondVariables p P t) := by
  unfold polynomialInSecondVariables
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply, h]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP => rcases i with j | j <;> simp [hP]

theorem isChow_map_galoisExtendCompletion₄ {X : Ctx p} {M : L0.Mod X} (z : Pt M) (δ : ℕ) (Ch : BigradedPolynomial p (M.d + 1)) (hC : IsChow p z δ Ch)
    (σ : padicAbsGaloisGroup p) (γ : z.G.CC ≃+* z.G.CC) (h1 : ∀ a, γ (z.G.io a) = z.G.io (σ • a)) (h2 : ∀ j, γ (z.G.θ j) = z.G.θ j)
    (h3 : ∀ y, z.IsVisible₂ y → z.IsVisible₂ fun j => γ (y j)) (h4 : ∀ y, z.IsVisible₂ y → z.IsVisible₂ fun j => γ.symm (y j)) :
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
end AbsoluteGrothendieck.LevelTower.Yy
