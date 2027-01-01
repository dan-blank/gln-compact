import Functoriality.SmallRank.TraceFormula.CMBaseChange.InfinitePlaces
import Functoriality.SmallRank.TraceFormula.LocalBaseChangeMatching.UnitElements
import Functoriality.SmallRank.Assembly.SimpleTraceFormula.BaseChangeIdentity
open scoped NumberField Topology Classical
open Matrix Filter Polynomial MeasureTheory NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open AutomorphicRepresentationsGL (GA RP CP)
noncomputable section
namespace UnitaryWhittaker.R.Unit
open SimpleTraceFormula SimpleTraceFormula.Unit
open SimpleTraceFormula.AdelicGroupAwayFromS (mem_awayFromFinset_iff awayFromFinset_ext Good)
open SimpleTraceFormula.Desc (nrm_tw nrm_succ nrm_zero)
section
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] {n d : ℕ} {S : Finset (Pl F)}
  {SL : Finset (Pl L)} {jS : FiniteAdelicGLAwayFrom₂ n S →* FiniteAdelicGLAwayFrom₂ n SL} {θS : FiniteAdelicGLAwayFrom₂ n SL ≃ₜ* FiniteAdelicGLAwayFrom₂ n SL} (A : GluedBaseChangeData jS θS d)
include A
open SimpleTraceFormula.Unit.GluedBaseChangeData in
theorem om' (hAP : AdelicToriProperties) (hn : 0 < n) (μ : Measure (FiniteAdelicGLAwayFrom₂ n S)) (μ' : Measure (FiniteAdelicGLAwayFrom₂ n SL)) (hμ : μ.IsHaarMeasure) (hμ' : μ'.IsHaarMeasure) :
    0 < μ.real (IntegralSubgroupAwayFromS n S) ∧ 0 < μ'.real (IntegralSubgroupAwayFromS n SL) ∧
      OrbitalIntegralsMatch jS θS d μ μ' (HasRegularRationalCharpoly _) (μ'.real (IntegralSubgroupAwayFromS n SL) / μ.real (IntegralSubgroupAwayFromS n S) : ℝ) (one SL) (one S) := by
  have := A.sF.lgS S
  have := A.sL.lgS SL
  have := A.sF.uhS S μ hμ
  have := A.sL.uhS SL μ' hμ'
  have hKc := isCompact_integralSubgroupAwayFromS A.sF S
  have hKo := isOpen_integralSubgroupAwayFromS A.sF S
  have hKc' := isCompact_integralSubgroupAwayFromS A.sL SL
  have hKo' := isOpen_integralSubgroupAwayFromS A.sL SL
  have pos : ∀ {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] (m : Measure G) [m.IsHaarMeasure]
      (K : Subgroup G), IsCompact (K : Set G) → IsOpen (K : Set G) → 0 < m.real K := fun m _ K h1 h2 =>
    ENNReal.toReal_pos (h2.measure_pos m ⟨1, one_mem K⟩).ne' h1.measure_lt_top.ne
  refine ⟨pos μ _ hKc hKo, pos μ' _ hKc' hKo', fun γ hγ => ⟨fun δ h1 h2 ν hν => ?_, fun ⟨g, hg⟩ => ?_⟩⟩
  · obtain ⟨hS, hG, -, comm, hprp, commF⟩ := A.reg hAP hn hγ
    by_cases hY : ∃ g₀, g₀⁻¹ * γ * g₀ ∈ IntegralSubgroupAwayFromS n S
    · obtain ⟨g₀, hg₀⟩ := hY
      obtain ⟨d', e1, e2, e3⟩ := A.exist_d hg₀
      obtain ⟨-, tp2⟩ := A.tp hAP hn
      obtain ⟨-, cd, -⟩ := tp2 γ hγ d' e1 e2
      obtain ⟨k, hk1, hk2⟩ := A.hilbert90_twistedConj_of_norm_eq hn γ hS hG e1 e2 h1 h2
      have ck : ∀ t ∈ ElementCentralizer γ, Commute k (jS t) := fun t ht => comm _ (Subgroup.mem_centralizer_singleton_iff.2 hk1.eq) _
        (Subgroup.mem_centralizer_singleton_iff.2 (by rw [← map_mul, ← map_mul, Subgroup.mem_centralizer_singleton_iff.1 ht]))
      have hB := SimpleTraceFormula.omB _ _ μ' jS A.θm (one SL) γ d' k ν A.inclusion_isClosedEmbedding θS.continuous A.θj_g (A.sL.one_locConstCompact SL).1.continuous
        (isClosed_Cz_of_t2Space γ) commF hν cd ck
      have hA := SimpleTraceFormula.omA _ _ μ μ' jS A.θm (IntegralSubgroupAwayFromS n S) (IntegralSubgroupAwayFromS n SL) (one S) (one SL) γ d' ν A.inclusion_isClosedEmbedding θS.continuous hKc hKo hKc' hKo' A.jS_mem_KS_iff
        A.θj_g one_eq one_eq (isClosed_Cz_of_t2Space γ) commF hν hprp cd (A.twisted_conj_integral_iff e2 e3)
      rw [hk2]
      exact hB.trans hA
    · have z1 : ∀ x : FiniteAdelicGLAwayFrom₂ n SL, one SL ((θS x)⁻¹ * δ * x) = 0 := fun x => by
        rw [one_eq, if_neg]
        intro hq
        have := A.norm_mem_integralSubgroupAwayFromS hq d
        rw [A.nrm_tw', h2] at this
        exact hY (A.conj_g γ x this)
      have z2 : ∀ x : FiniteAdelicGLAwayFrom₂ n S, one S ((id x)⁻¹ * γ * x) = 0 := fun x => by
        rw [one_eq, if_neg]
        exact fun h => hY ⟨x, h⟩
      simp only [TwistedOrbitalIntegral₂, z1, z2, integral_zero, mul_zero]
  · have hg' : g⁻¹ * γ * g ∈ IntegralSubgroupAwayFromS n S := by
      by_contra h
      exact hg (by rw [one_eq, if_neg h])
    obtain ⟨d', e1, e2, -⟩ := A.exist_d hg'
    exact ⟨d', e1, e2⟩
end
end UnitaryWhittaker.R.Unit
