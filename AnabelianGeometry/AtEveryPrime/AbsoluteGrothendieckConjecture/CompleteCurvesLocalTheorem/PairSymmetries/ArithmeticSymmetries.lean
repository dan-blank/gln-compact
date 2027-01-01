import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PairSymmetries.ArithmeticSymmetries
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.ClosedGroupStatements
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PairSymmetries.NormaliserSymmetry
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCocycleStatements
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneOccurrence.TateVanishing


namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.L0 Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem two_le_prime_pairSymmetries_atEveryPrime (X : CtxAtEveryPrime p) : 2 ≤ p := by
  have h2 : 2 ≤ p := X.hyp.1.1
  have h3 := (Fact.out : p.Prime).two_le
  omega

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.TransportRankOne.Pair



namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.L0 Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

def isFormCoboundaryNearOneAtEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (v : X.F) (c : Fin M.h → ℂ_[p]) (b : ℂ_[p]) : Prop :=
  ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ ∀ τ : X.H0, (τ : padicInertiaSubgroup p) ∈ H →
    v⁻¹ * X.ρ τ v ∈ M.V ∧ form c (M.ab (v⁻¹ * X.ρ τ v)) =
      chi p ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • b - b

theorem isFormCoboundaryNearOne_of_pow_smul_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (v : X.F) (c : Fin M.h → ℂ_[p]) (n : ℕ) (b : ℂ_[p])
    (h : isFormCoboundaryNearOneAtEveryPrime M v ((p : ℂ_[p]) ^ n • c) ((p : ℂ_[p]) ^ n * b)) : isFormCoboundaryNearOneAtEveryPrime M v c b := by
  obtain ⟨H, ho, hH⟩ := h
  refine ⟨H, ho, fun τ hτ => ⟨(hH τ hτ).1, ?_⟩⟩
  have e := (hH τ hτ).2
  rw [form_smul_left₃, galois_smul_prime_pow_mul] at e
  have hp : (p : ℂ_[p]) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  exact mul_left_cancel₀ hp (by linear_combination e)

theorem isFormCoboundaryNearOne_mul_eq_add_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (v w : X.F) (hw : w ∈ M.V) (c : Fin M.h → ℂ_[p])
    (hc : M.ClosedFormHasWeight 1 c) (b b' : ℂ_[p]) (h : isFormCoboundaryNearOneAtEveryPrime M v c b) (h' : isFormCoboundaryNearOneAtEveryPrime M (v * w) c b') :
    b' = b + form c (M.ab w) := by
  obtain ⟨H, ho, hH⟩ := h
  obtain ⟨H', ho', hH'⟩ := h'
  obtain ⟨K, hKo, hKle, -, hE⟩ := hc
  obtain ⟨-, -, act, c0, up, U, hP, -, -⟩ := M.ex
  have key := AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightOneOccurrence.tateTwistNoInvariants_holds_atEveryPrime (p := p) X.hyp.1.1 (H ⊓ H' ⊓ K ⊓ act.G) 1 (b' - b - form c (M.ab w))
    (by
      rw [Subgroup.coe_inf, Subgroup.coe_inf, Subgroup.coe_inf]
      exact ((ho.inter ho').inter hKo).inter act.G_open) one_ne_zero (fun τ hτ => by
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hτ
      have h0 : τ ∈ X.H0 := hKle h3
      obtain ⟨m1, e1⟩ := hH ⟨τ, h0⟩ h1
      obtain ⟨-, e2⟩ := hH' ⟨τ, h0⟩ h2
      have hρ : X.ρ ⟨τ, h0⟩ w ∈ M.V := (hP.2.1 ⟨τ, h0⟩ h4 w).2 hw
      have hch : cyclotomicCharPow p τ 1 = chi p (τ : padicAbsGaloisGroup p) := by
        unfold cyclotomicCharPow
        rw [zpow_one]; rfl
      have e3 : form c (M.ab (X.ρ ⟨τ, h0⟩ w)) =
          cyclotomicCharPow p τ 1 * (τ : padicAbsGaloisGroup p) • form c (M.ab w) := hE ⟨τ, h0⟩ h3 ⟨w, hw⟩ hρ
      have e4 : (v * w)⁻¹ * X.ρ ⟨τ, h0⟩ (v * w) = w⁻¹ * (v⁻¹ * X.ρ ⟨τ, h0⟩ v) * X.ρ ⟨τ, h0⟩ w := by
        rw [map_mul]; group
      rw [e4, pair_ab_mul_atEveryPrime p M act hP (M.V.mul_mem (M.V.inv_mem hw) m1) hρ,
        pair_ab_mul_atEveryPrime p M act hP (M.V.inv_mem hw) m1, pair_ab_inv_atEveryPrime p M act hP hw, form_map_add, form_map_add,
        form_map_neg, e1, e3, hch] at e2
      show cyclotomicCharPow p τ 1 * (τ : padicAbsGaloisGroup p) • (b' - b - form c (M.ab w)) = _
      rw [hch, galois_smul_sub_cp, galois_smul_sub_cp]
      simp only at e2
      linear_combination -e2)
  linear_combination key

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.TransportRankOne.Pair
