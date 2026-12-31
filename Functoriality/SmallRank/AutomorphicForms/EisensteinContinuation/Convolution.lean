import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.MetaplecticBasic
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.AdelicCoverTopology
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.MinkowskiPairingBruhat
import Functoriality.SmallRank.AutomorphicForms.GlobalIntertwiningOperator.IntegralLemmas
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.C
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {m : SymplecticMeasureData F S0 n} {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ}
open EisensteinContinuation.D
theorem int_mem {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {Γ : Subgroup H} {𝒩 : Set (Subgroup H)} {μ : Measure H} {D : Set H}
    (hD : μ D < ⊤) {σ : Submodule ℂ (H → ℂ)} (hσ : ClosedInv Γ 𝒩 μ D σ) {X : Type} [MeasurableSpace X]
    {ν : Measure X} [SFinite ν] {G : X → H → ℂ} (hG : Measurable G.uncurry) (h1 : ∀ x, G x ∈ σ) {b : X → ℝ}
    (hb : Integrable b ν) (hm : Measurable b) (h2 : ∀ x a, ‖G x a‖ ≤ b x) : (fun a => ∫ x, G x a ∂ν) ∈ σ := by
  have : IsFiniteMeasure (μ.restrict D) := isFiniteMeasure_restrict.2 hD.ne
  have c : Continuous fun a => ∫ x, G x a ∂ν := continuous_of_dominated
    (fun a => (hG.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    (fun a => .of_forall fun x => h2 x a) hb (.of_forall fun x => (hσ.1 (h1 x)).1)
  have l2 : MemLp (fun a => ∫ x, G x a ∂ν) 2 (μ.restrict D) := MemLp.of_bound c.aestronglyMeasurable _
    (.of_forall fun a => norm_integral_le_of_norm_le hb (.of_forall fun x => h2 x a))
  have e : (fun a => ∫ x, G x a ∂ν) = fun a => ∫ x, (b x : ℂ) * (((b x : ℂ))⁻¹ • G x) a ∂ν :=
    funext fun a => integral_congr_ae (.of_forall fun x => by
      by_cases h : b x = 0
      · simpa [h] using h2 x a
      · simp [h])
  refine hσ.2.2 _ ⟨c, fun γ hγ g => by simp only [(hσ.1 (h1 _)).2.1 γ hγ], l2, fun U hU ρ E q g => ?_⟩ ?_
  · have : IsProbabilityMeasure (ρ.restrict E) := ⟨by simp [q.2.2.1]⟩
    rw [integral_integral_swap]
    · simp only [(hσ.1 (h1 _)).2.2.2 U hU ρ E q g, integral_zero]
    · refine ((integrable_const (1 : ℝ)).mul_prod hb).mono' (hG.comp (measurable_snd.prodMk
        ((measurable_subtype_coe.comp measurable_fst).mul_const g))).aestronglyMeasurable (.of_forall fun p => ?_)
      rw [one_mul]; exact h2 _ _
  · rw [e] at l2 ⊢
    refine WhittakerL2Bounds.approx (B := eLpNorm (fun _ => (1 : ℝ)) 2 (μ.restrict D)) hb.ofReal
      (((Complex.measurable_ofReal.comp (hm.comp measurable_fst)).inv).mul hG) (memLp_const _).eLpNorm_ne_top
      (fun x => eLpNorm_mono (hσ.1 (σ.smul_mem _ (h1 x))).1.aestronglyMeasurable fun a => ?_) σ (fun x => σ.smul_mem _ (h1 x)) l2
    rw [Pi.smul_apply, norm_smul, norm_inv, Complex.norm_real, norm_one]
    exact inv_mul_le_one_of_le₀ ((h2 x a).trans (le_abs_self _)) (norm_nonneg _)
end EisensteinContinuation.C
end
end
