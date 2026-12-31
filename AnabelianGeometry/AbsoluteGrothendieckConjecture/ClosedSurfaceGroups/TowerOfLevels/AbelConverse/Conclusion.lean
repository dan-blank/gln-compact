import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Definitions.Notation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Definitions.TowerStatements

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.PointsSpecialisationsForms.Lr
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0
  Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem lr_span_zero (hC : InC p) {X : Ctx p} (M : Mod X) (z : Pt M) (v : Fin M.h → z.G.CC)
    (h0 : ∀ c : Fin M.h → ℂ_[p], M.FormHasWeight₂ 0 c → z.G.frm c v = 0) (h1 : ∀ j, z.G.frm (z.c j) v = 0) : v = 0 := by
  obtain ⟨act, c, up, U, hP, -, ⟨hHT, -⟩, hc, -⟩ := (((hC.ex.2.2.2 X).2.2 M).2.2.2.2 z).2
  have hu : ∀ l a, form (fun i => up l (Pi.single i 1)) a = up l (toV p a) := fun l a =>
    (Tp.continuous_addHom_toV_eq_sum _ (hHT.2.2.2.1 l) a).symm
  have hw : ∀ l, M.FormHasWeight₂ 0 fun i => up l (Pi.single i 1) := fun l => by
    refine ⟨act.G, act.G_open, hP.1, ⟨?_, fun a b => ?_⟩, fun σ hσ u hu' => ?_⟩
    · simp only [hu]
      refine (hHT.2.2.2.1 l).comp (continuous_pi fun i => continuous_subtype_val.comp ?_)
      exact (hP.2.2.1 i).1.restrict
    · simp only [hu]
      rw [← map_add]
      congr 1
      funext i
      exact congrArg Subtype.val ((hP.2.2.1 i).2 a a.2 b b.2)
    · simp only [hu]
      rw [zpow_zero, Units.val_one, map_one, one_mul, ← hHT.2.2.2.2.2.2.1 σ hσ]
      congr 1
      funext i
      exact hP.2.2.2.2 σ hσ u u.2 i
  have h2 : v ᵥ* (linearFormMatrix c up).map z.G.io = 0 := by
    funext k
    rw [vecMul, dotProduct, Pi.zero_apply]
    induction k using Fin.addCases with
    | left j =>
      rw [← h1 j, GF.frm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : (Pi.single i 1 : padicRationalSpace p M.h) = toV p (Pi.single i 1) := funext fun l => by
        by_cases h : l = i <;> simp [toV, h]
      rw [Matrix.map_apply, linearFormMatrix_left, e, hc, form, Finset.sum_eq_single i
        (fun l _ hl => by simp [Pi.single_eq_of_ne hl]) (by simp)]
      simp [mul_comm]
    | right l =>
      rw [← h0 _ (hw l), GF.frm]
      exact Finset.sum_congr rfl fun i _ => by rw [Matrix.map_apply, linearFormMatrix_right, mul_comm]
  have h3 := congrArg (· ᵥ* (linearFormMatrixInv c up).map z.G.io) h2
  simp only [vecMul_vecMul, zero_vecMul] at h3
  rwa [← Matrix.map_mul, linearFormMatrix_mul_linearFormMatrixInv hHT, Matrix.map_one _ (map_zero _) (map_one _), vecMul_one] at h3

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.PointsSpecialisationsForms.Lr
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.PointsSpecialisationsForms.Lr
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0 AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂ AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues AbsoluteGrothendieck.CompleteCurveLocalTheorem.PointsSpecialisationsForms.Lv Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def lr_Pack {X : Ctx p} {M : Mod X} (z : Pt M) (XX : Finset z.G.CC) : Prop :=
  ∃ (δ : ℕ) (U : Fin δ → Fin (M.d + 1) → z.G.CC) (MU : Fin δ → z.G.CC)
    (A B : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]) (w : z.G.CC → Fin (M.d + 1) → z.G.CC),
    A * B = 1 ∧ B * A = 1 ∧ (∀ a, U a 0 = 1) ∧ Function.Injective U ∧ (∀ a, MU a ≠ 0) ∧
    (∀ a, ∑ l, z.G.θ l * lr_mv z.G.io B (U a) l = 0) ∧
    (∀ x ∈ XX, z.E x = 0 ∨ (w x ≠ 0 ∧ ∃ ρ : z.G.CC, ρ ≠ 0 ∧ ∀ j k, z.E x j k = ρ * w x j * w x k)) ∧
    (∀ a j k, lr_S XX (fun x => (z.m x : z.G.CC)) z.E w (lr_mv z.G.io B (U a)) j k =
      MU a * lr_mv z.G.io B (U a) j * lr_mv z.G.io B (U a) k) ∧
    (∀ v, v ≠ 0 → (∀ a (c : z.G.CC), v ≠ c • lr_mv z.G.io B (U a)) →
      lr_S XX (fun x => (z.m x : z.G.CC)) z.E w v = 0) ∧
    (∀ mm, MvPolynomial.coeff mm (∏ a, ∑ j, MvPolynomial.C (U a j) * MvPolynomial.X j) ∈
      IntermediateField.adjoin ℂ_[p] (Set.range z.G.θ)) ∧
    (∀ a, Algebra.trdeg ℂ_[p] (Rat p (U a)) ≤ 1) ∧
    ∀ a, ∃ H G V W : MvPolynomial (Fin (M.d + 1)) ℂ_[p], ∀ a',
      (∀ P : MvPolynomial (Fin (M.d + 1)) ℂ_[p],
        MvPolynomial.aeval (U a) P = 0 ↔ MvPolynomial.aeval (U a') P = 0) →
      ∀ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F)
        (D : Fin (M.d + 1) → z.G.CC → z.G.CC), isLogDerivations (z.G.ext hL) D →
        MvPolynomial.aeval (U a') V / MvPolynomial.aeval (U a') W ∈ L →
        ∀ i, MU a' * U a' i = MvPolynomial.aeval (U a') H / MvPolynomial.aeval (U a') G *
          ∑ l, z.G.io (A i l) * (z.G.θ l)⁻¹ *
            D l (MvPolynomial.aeval (U a') V / MvPolynomial.aeval (U a') W)

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.PointsSpecialisationsForms.Lr
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.PointsSpecialisationsForms.Lr
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0 MvPolynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem lr_last {X : Ctx p} {M : Mod X} (z : Pt M) (XX : Finset z.G.CC) (w : z.G.CC → Fin (M.d + 1) → z.G.CC)
    {δ : ℕ} (U : Fin δ → Fin (M.d + 1) → z.G.CC) (MU : Fin δ → z.G.CC)
    (A B : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]) (hAB : A * B = 1) (hBA : B * A = 1)
    (hU0 : ∀ a, U a 0 = 1)
    (hvis : ∀ y, z.IsClosedVisible y ↔ y ≠ 0 ∧ ∃ (a : Fin δ) (la : z.G.CC), y = la • lr_mv z.G.io B (U a))
    (hfrm : ∀ XX', z.Reps XX' → ∀ y j k, z.G.frm (z.c j) (fun i => z.etaAt XX' y i k) =
      lr_S XX (fun x => (z.m x : z.G.CC)) z.E w y j k)
    (h1 : ∀ a j k, lr_S XX (fun x => (z.m x : z.G.CC)) z.E w (lr_mv z.G.io B (U a)) j k =
      MU a * lr_mv z.G.io B (U a) j * lr_mv z.G.io B (U a) k)
    (hform : ∀ a, ∃ H G V W : MvPolynomial (Fin (M.d + 1)) ℂ_[p], ∀ a',
      (∀ P : MvPolynomial (Fin (M.d + 1)) ℂ_[p],
        MvPolynomial.aeval (U a) P = 0 ↔ MvPolynomial.aeval (U a') P = 0) →
      ∀ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F)
        (D : Fin (M.d + 1) → z.G.CC → z.G.CC), isLogDerivations (z.G.ext hL) D →
        MvPolynomial.aeval (U a') V / MvPolynomial.aeval (U a') W ∈ L →
        ∀ i, MU a' * U a' i = MvPolynomial.aeval (U a') H / MvPolynomial.aeval (U a') G *
          ∑ l, z.G.io (A i l) * (z.G.θ l)⁻¹ *
            D l (MvPolynomial.aeval (U a') V / MvPolynomial.aeval (U a') W)) :
    ∀ y, z.IsClosedVisible y → ∀ XX, z.Reps XX → ∃ (g : Fin (M.d + 1) → L0.Rat p y) (v : L0.Rat p y),
        ∀ (φ : L0.Rat p y →ₐ[ℂ_[p]] z.G.CC) (y' : Fin (M.d + 1) → z.G.CC), z.IsClosedVisible y' →
        (∀ (j k : Fin (M.d + 1)) (r : L0.Rat p y), (r : z.G.CC) = y j / y k → φ r = y' j / y' k) →
        ∀ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC)
          (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (D : Fin (M.d + 1) → z.G.CC → z.G.CC), isLogDerivations (z.G.ext hL) D →
          (∀ r, φ r ∈ L) → ∀ j k,
            z.G.frm (z.c j) (fun i => z.etaAt XX y' i k) * z.G.θ k = φ (g j) * D k (φ v) := by
  intro y hy XX' hXX'
  obtain ⟨hy0, a, la, hya⟩ := (hvis y).1 hy
  obtain ⟨H, G, V, W, hf⟩ := hform a
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hy0
  let r : Fin (M.d + 1) → L0.Rat p y := fun l => ⟨y l / y b, IntermediateField.subset_adjoin _ _ ⟨l, b, rfl⟩⟩
  let u : Fin (M.d + 1) → L0.Rat p y := fun i =>
    (∑ l, algebraMap ℂ_[p] _ (A i l) * r l) / ∑ l, algebraMap ℂ_[p] _ (A 0 l) * r l
  have hu : ∀ (ψ : L0.Rat p y →ₐ[ℂ_[p]] z.G.CC) (y' : Fin (M.d + 1) → z.G.CC) (a' : Fin δ) (la' : z.G.CC),
      y' = la' • lr_mv z.G.io B (U a') → y' b ≠ 0 → (∀ l, ψ (r l) = y' l / y' b) → ∀ i, ψ (u i) = U a' i :=
    fun ψ y' a' la' e h0 hr i => by
      rw [lr_ratio z.G.io hAB (hU0 a') e h0 i]
      simp only [u, map_div₀, map_sum, map_mul, AlgHom.commutes, hr]
      rfl
  have hp : ∀ (ψ : L0.Rat p y →ₐ[ℂ_[p]] z.G.CC) (U' : Fin (M.d + 1) → z.G.CC), (∀ i, ψ (u i) = U' i) →
      ∀ P : MvPolynomial (Fin (M.d + 1)) ℂ_[p], ψ (aeval u P) = aeval U' P := fun ψ U' h P => by
    rw [← AlgHom.comp_apply, comp_aeval, funext h]
  refine ⟨fun j => (∑ m, algebraMap ℂ_[p] _ (B j m) * u m) * (aeval u H / aeval u G), aeval u V / aeval u W,
    fun φ y' hy' hφ L x0 F hL D hD hr j k => ?_⟩
  obtain ⟨hy0', a', la', hya'⟩ := (hvis y').1 hy'
  have hb' : y' b ≠ 0 := fun h => by
    have := hφ b b 1 (by rw [div_self hb]; rfl)
    rw [map_one, h, div_zero] at this
    exact one_ne_zero this
  have e1 := hu φ y' a' la' hya' hb' fun l => hφ l b _ rfl
  have e2 := hp φ _ e1
  have e3 := hp (L0.Rat p y).val _ (hu (L0.Rat p y).val y a la hya hb fun l => rfl)
  have e4 : φ (aeval u V / aeval u W) = aeval (U a') V / aeval (U a') W := by rw [map_div₀, e2, e2]
  have e5 := hf a' (fun P => by
    rw [← e2, ← e3, map_eq_zero φ, map_eq_zero (L0.Rat p y).val])
    L x0 F hL D hD (e4 ▸ hr _)
  have hθ : z.G.θ k ≠ 0 := fun h => by
    have := z.G.gauss (MvPolynomial.X k)
    rw [eval₂_X, mvPolynomialGaussNorm, support_X, Finset.sup_singleton, coeff_X, h] at this
    simp at this
  have e6 : MU a' * lr_mv z.G.io B (U a') k = aeval (U a') H / aeval (U a') G *
      ((z.G.θ k)⁻¹ * D k (aeval (U a') V / aeval (U a') W)) := by
    rw [← congrFun (lr_mv_back z.G.io hBA fun l => (z.G.θ l)⁻¹ * D l (aeval (U a') V / aeval (U a') W)) k,
      lr_mv, lr_mv, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_left_comm, e5, mul_left_comm, lr_mv]
    simp only [mul_assoc]
  rw [hfrm XX' hXX', hya', lr_S_smul _ _ _ _ _ _ (fun h => hy0' (by rw [hya', h, zero_smul])), h1, e4, map_mul,
    map_div₀, e2, e2, map_sum, mul_right_comm (MU a'), e6]
  simp only [map_mul, AlgHom.commutes, e1]
  change _ = lr_mv z.G.io B (U a') j * _ * _
  field_simp

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.PointsSpecialisationsForms.Lr
end
