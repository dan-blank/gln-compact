import Functoriality.SmallRank.LFunctions.DedekindConjecture.LocalStatements
import Functoriality.SmallRank.Adeles.ThetaSums.MirabolicUnfolding
import Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.RapidDecay
import Functoriality.SmallRank.LFunctions.RankinSelbergGeneric.DualIntegral
import Functoriality.SmallRank.LFunctions.DedekindConjecture.PureTensorDivisibility
import Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.HeckeLFunction
import Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.ProductRegrouping
import Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
import Functoriality.SmallRank.RealGroups.ArchimedeanTemperedness.HeckeInfinityType
import Functoriality.SmallRank.LFunctions.RankinSelberg.Main
import Functoriality.SmallRank.LFunctions.ArtinConjecture.FormalEulerProduct
import Functoriality.SmallRank.LFunctions.ArtinConjecture.IntermediateStatements
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ENNReal
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (scA aI G1 Γ1)
open RankinSelbergTheory (G ArchimedeanGL₃ GF RightDerivativesBounded₂ Fix IsRationalFundamentalDomain IsSmoothBoundedCuspidal EqualRankIntegral₂ pureTensor₃ lr ad RapidDecayWithFourier Bd nd FT)
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture
namespace TwoVectorContinuationBounds
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem norm_int_le {μ : Measure (G K n)} {DP : Set (G K n)} {F : G K n → ℂ} {Ψ : RankinSelbergTheory.AdelicRowVector K (Fin n) → ℂ} {s : ℂ} {T : ℝ}
    (T0 : 0 ≤ T) (hI : IntegrableOn (fun g => F g * (Ψ (lr g) * (ad g : ℂ) ^ s)) DP μ)
    (h : ∫⁻ g in DP, ‖F g‖ₑ * ‖Ψ (lr g)‖ₑ * ENNReal.ofReal (ad g ^ s.re) ∂μ ≤ ENNReal.ofReal T) :
    ∫ g in DP, ‖F g * (Ψ (lr g) * (ad g : ℂ) ^ s)‖ ∂μ ≤ T := by
  rw [integral_norm_eq_lintegral_enorm hI.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal T0 (le_trans (le_of_eq ?_) h)
  refine lintegral_congr fun g => ?_
  rw [enorm_mul, enorm_mul, mul_assoc, ← ofReal_norm ((ad g : ℂ) ^ s), Complex.norm_cpow_eq_rpow_re_of_pos (RankinSelbergTheory.ad_pos g)]

theorem cont_alg {J E₀ : ℂ → ℂ} {R a b : ℂ} {N : ℝ} (hN : N ≠ 0) (dE : Differentiable ℂ E₀)
    (h : ∀ s : ℂ, 1 < s.re → J s = E₀ s + R * (a / (N * (s - 1) + 0) - b / (N * s + 0))) :
    Cont (fun s => s * (s - 1) * E₀ s + R * (s * a - (s - 1) * b) / N) J := by
  refine ⟨((differentiable_id.mul (differentiable_id.sub_const 1)).mul dE).add
    (((((differentiable_id.mul_const a).sub ((differentiable_id.sub_const 1).mul_const b)).const_mul R)).div_const _), fun s hs => ?_⟩
  have s0 : s ≠ 0 := fun e => by simp [e] at hs; linarith
  have s1 : s - 1 ≠ 0 := fun e => by
    have : s = 1 := sub_eq_zero.1 e
    simp [this] at hs
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  rw [h s hs]
  field_simp
  ring

theorem e_bd {s E R a b : ℂ} {N M' c D A : ℝ} (h1 : ‖s‖ ≤ M') (h2 : ‖s - 1‖ ≤ M') (c0 : 0 ≤ c) (D0 : 0 ≤ D) (A0 : 0 ≤ A)
    (hE : ‖E‖ ≤ c * D * A) (hR : ‖R‖ ≤ c * D) :
    ‖s * (s - 1) * E + R * (s * a - (s - 1) * b) / N‖ ≤ (M' * M' * (c * A) + c * (M' * (‖a‖ + ‖b‖)) / |N|) * D := by
  have M0 : 0 ≤ M' := (norm_nonneg _).trans h1
  have p1 : ‖s * (s - 1) * E‖ ≤ M' * M' * (c * A) * D := by
    rw [norm_mul, norm_mul]
    calc _ ≤ M' * M' * (c * D * A) := by gcongr
      _ = _ := by ring
  have p2 : ‖s * a - (s - 1) * b‖ ≤ M' * (‖a‖ + ‖b‖) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, mul_add]
    gcongr
  have p3 : ‖R * (s * a - (s - 1) * b) / N‖ ≤ c * (M' * (‖a‖ + ‖b‖)) / |N| * D := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ c * D * (M' * (‖a‖ + ‖b‖)) / |N| := by gcongr
      _ = _ := by ring
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add p1 p3
    _ = _ := by ring

theorem re_gap (C₀ : Set ℂ) (hC : IsCompact C₀) : ∃ x : ℝ, 1 < x ∧ ((∀ s ∈ C₀, 1 < s.re) → ∀ s ∈ C₀, x ≤ s.re) := by
  by_cases h : (∀ s ∈ C₀, 1 < s.re) ∧ C₀.Nonempty
  · obtain ⟨s₀, h₀, hm⟩ := hC.exists_isMinOn h.2 Complex.continuous_re.continuousOn
    exact ⟨s₀.re, h.1 _ h₀, fun _ s hs => hm hs⟩
  · refine ⟨2, by norm_num, fun a s hs => ?_⟩
    exact absurd ⟨a, ⟨s, hs⟩⟩ h

end TwoVectorContinuationBounds

theorem TwoVectorContinuationBounds.continuation_bound_holds : BoundedContinuation := by
  intro K _ _ n μ DP U Φ Φv hn hμ hP hU hΦv
  have finiteSchwartzBruhat_prod₂ : RankinSelbergTheory.D.FiniteSchwartzBruhat (RankinSelbergTheory.EqualRankIntegral.PhF Φv) := (RankinSelbergTheory.D.isLocalBruhatFamily_of_admissible hΦv).finiteSchwartzBruhat_prod₂
  have sb : RapidDecayWithFourier (pureTensor₃ (⇑Φ) (RankinSelbergTheory.EqualRankIntegral.PhF Φv)) := RankinSelbergTheory.D.sb_of_schwartzBruhat_tensor Φ finiteSchwartzBruhat_prod₂
  refine ⟨sb.1.1, fun C₀ hC₀ => ?_⟩
  set Ψ := pureTensor₃ (⇑Φ) (RankinSelbergTheory.EqualRankIntegral.PhF Φv) with hΨ
  obtain ⟨N₁, p₁, b₁⟩ := sb.1.2
  obtain ⟨N₂, p₂, b₂⟩ := sb.2.2
  set L := N₁ * N₂ with hL
  have L0 : 0 < L := Nat.mul_pos p₁ p₂
  obtain ⟨M, hM⟩ := hC₀.isBounded.exists_norm_le
  obtain ⟨x', x1, hx'⟩ := TwoVectorContinuationBounds.re_gap C₀ hC₀
  let μ₁ : Measure (G1 K (Fin n)) := Measure.haar
  obtain ⟨D₁, -, hD₁⟩ := RankinSelbergTheory.L2.exists_fd (Γ1 K (Fin n))
  obtain ⟨c, k₁, C₁, c0, hJE⟩ := RankinSelbergTheory.D.je RankinSelbergTheory.A2.decay K n μ DP μ₁ D₁ U L (-M) M hn hμ hP inferInstance (hD₁ μ₁) hU L0
  obtain ⟨k₂, C₂, hJL⟩ := RankinSelbergTheory.D.jl RankinSelbergTheory.A2.decay K n μ DP U L x' M hn hμ hP hU L0 x1
  set k := max k₁ k₂ with hk
  obtain ⟨A₁, a₁⟩ := b₁ (k : ℝ)
  obtain ⟨A₂, a₂⟩ := b₂ (k : ℝ)
  have A₁0 := a₁.nonneg
  have A₂0 := a₂.nonneg
  set A := A₁ + A₂ with hA
  have A0 : 0 ≤ A := by positivity
  have e₁ : ∀ k' : ℕ, k' ≤ k → Bd L k' A Ψ := fun k' e =>
    a₁.mono (Nat.cast_le.2 e) (by linarith) N₂
  have e₂ : ∀ k' : ℕ, k' ≤ k → Bd L k' A (FT Ψ) := fun k' e => by
    have := a₂.mono (Nat.cast_le.2 e) (show A₂ ≤ A by linarith) N₁
    rwa [mul_comm] at this
  have nd0 : nd K (Fin n) ≠ 0 := by
    have : NeZero n := ⟨hn.ne'⟩
    exact RankinSelbergTheory.archimedeanDimension_pos.ne'
  set M' := |M| + 1 with hM'
  have M'0 : 0 ≤ M' := by positivity
  set T := ‖FT Ψ 0‖ + ‖Ψ 0‖ with hT
  have T0 : 0 ≤ T := by positivity
  set Q := M' * M' * (|C₁| * A) + |C₁| * (M' * T) / |nd K (Fin n)| with hQ
  have Q0 : 0 ≤ Q := by positivity
  have C0 : 0 ≤ |C₂| * A := by positivity
  refine ⟨k, Q + |C₂| * A, by positivity, fun φ φ' B B' hφ hf hB hφ' hB' ha => ?_⟩
  have B0 : 0 ≤ B := (norm_nonneg _).trans (RankinSelbergTheory.D.norm_le_of_seminormBound hB 1)
  have B0' : 0 ≤ B' := (norm_nonneg _).trans (RankinSelbergTheory.D.norm_le_of_seminormBound hB' 1)
  have ha0 : ∀ (τ : ℝ) g, φ (scA (aI τ) * g) * φ' (scA (aI τ) * g) = Complex.exp (0 * τ) * (φ g * φ' g) := fun τ g => by
    simpa using ha τ g
  obtain ⟨E₀, dE, bE, R, hR, hs⟩ : ∃ E₀ : ℂ → ℂ, Differentiable ℂ E₀ ∧ (∀ s : ℂ, -M ≤ s.re → s.re ≤ M → ‖E₀ s‖ ≤ C₁ * B * B' * A) ∧
      ∃ R : ℂ, ‖R‖ ≤ C₁ * B * B' ∧ ∀ s : ℂ, 1 < s.re →
        IntegrableOn (fun g => φ g * φ' g * (Ψ (lr g) * (ad g : ℂ) ^ s)) DP μ ∧ EqualRankIntegral₂ μ DP φ φ' Ψ s =
          E₀ s + R * (FT Ψ 0 / (nd K (Fin n) * (s - 1) + 0) - Ψ 0 / (nd K (Fin n) * s + 0)) := by
    obtain ⟨E₀, dE, bE, h⟩ := hJE φ φ' B B' Ψ A 0 hφ hf
      (RankinSelbergTheory.D.rightDerivativesBounded_mono hB (le_max_left _ _)) hφ' (RankinSelbergTheory.D.rightDerivativesBounded_mono hB' (Nat.zero_le _)) sb (e₁ _ (le_max_left _ _))
      (e₂ _ (le_max_left _ _)) rfl ha0
    exact ⟨E₀, dE, bE, _, h.1, fun s hs => (h.2 s).1 hs⟩
  have D0 : 0 ≤ B * B' := by positivity
  refine ⟨⟨_, TwoVectorContinuationBounds.cont_alg nd0 dE fun s h => (hs s h).2, fun s hsC => ?_⟩, fun s hsC h1 hall => ⟨(hs s h1).1, ?_⟩⟩
  · have m1 : ‖s‖ ≤ M := hM s hsC
    have m2 : ‖s‖ ≤ M' := by have := le_abs_self M; linarith
    have m3 : ‖s - 1‖ ≤ M' := by
      have := norm_sub_le s 1
      have := le_abs_self M
      simp only [norm_one] at *
      linarith
    have r := abs_le.1 ((Complex.abs_re_le_norm s).trans m1)
    have := TwoVectorContinuationBounds.e_bd (A := A) m2 m3 (a := FT Ψ 0) (b := Ψ 0) (N := nd K (Fin n)) (c := |C₁|) (D := B * B') (E := E₀ s) (R := R)
      (abs_nonneg _) D0 A0 (by
        refine (bE s r.1 r.2).trans ?_
        have := le_abs_self C₁
        have : 0 ≤ B * B' * A := by positivity
        nlinarith)
      (by
        refine hR.trans ?_
        have := le_abs_self C₁
        nlinarith)
    refine this.trans ?_
    have : 0 ≤ |C₂| * A * (B * B') := by positivity
    rw [mul_assoc (Q + _)]
    nlinarith
  · have := hJL φ φ' B B' Ψ A 0 hφ hf (RankinSelbergTheory.D.rightDerivativesBounded_mono hB (le_max_right _ _)) hφ' (RankinSelbergTheory.D.rightDerivativesBounded_mono hB' (Nat.zero_le _))
      (e₁ _ (le_max_right _ _)) rfl ha0 s.re (hx' hall s hsC) ((Complex.re_le_norm s).trans (hM s hsC))
    refine TwoVectorContinuationBounds.norm_int_le (F := fun g => φ g * φ' g) (by positivity) (hs s h1).1 (this.trans (ENNReal.ofReal_le_ofReal ?_))
    have := le_abs_self C₂
    have e : 0 ≤ B * B' * A := by positivity
    have e2 : 0 ≤ Q * (B * B') := by positivity
    rw [mul_assoc (Q + _)]
    nlinarith
end DedekindConjecture
end
end
section
namespace DedekindConjecture

theorem pureTensorZetaDivisibility_of (h1 : UnfoldingPureTensors) (h2 : FiniteIntegralsEntireMultiple) (h3 : ArchimedeanIntegralHolomorphic) (h4 : GaugeG) (h5 : SmoothVectorsInfinitesimalChar) : PureTensorZetaDivisibility := TwoVectorContinuationBounds.pureTensorZetaDivisibility_of_unfolding h1 h2 h3 h4 h5

theorem boundedContinuation_holds : BoundedContinuation := TwoVectorContinuationBounds.continuation_bound_holds

end DedekindConjecture
end
section
open NumberField Filter Topology Complex
open scoped Classical
noncomputable section
namespace DedekindConjecture.zk
open AutomorphicRepresentationsGL CharactersWithLocalConditions

def RR (k : Type) [Field k] [NumberField k] (s : ℂ) : ℂ := (∏ _w : RP k, (Gammaℝ s)⁻¹) * ∏ _w : CP k, (Gammaℂ s)⁻¹

end DedekindConjecture.zk
end
end
