import ArtinConjecture.GaloisFields.Families.Statements.Defs
import ArtinConjecture.GaloisFields.Statements.CochainOperators.WeylModuleLattices
import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.Basic
import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.HeckeModuleForm
import ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.Basic
import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.BottomDegree
set_option autoImplicit false
open IsDedekindDomain NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EigenvalueIntegrality
open DworkFamily.St (Ql)
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

lemma norm_le_of_int {y : Ql p} (hy : IsIntegral ℤ y) : ‖y‖ ≤ 1 := by
  by_contra hc
  push Not at hc
  obtain ⟨P, hP, hz⟩ := hy
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree] at hz
  simp only [map_one, one_mul] at hz
  have hn : 0 < P.natDegree := by
    rcases Nat.eq_zero_or_pos P.natDegree with h0 | h0
    · simp [h0] at hz
    · exact h0
  have hlt : ‖∑ k ∈ Finset.range P.natDegree, (algebraMap ℤ (Ql p)) (P.coeff k) * y ^ k‖ < ‖y‖ ^ P.natDegree := by
    obtain ⟨k, hk, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (Finset.nonempty_range_iff.2 hn.ne') (fun k => (algebraMap ℤ (Ql p)) (P.coeff k) * y ^ k)
    refine hle.trans_lt ?_
    rw [norm_mul, norm_pow]
    calc ‖(algebraMap ℤ (Ql p)) (P.coeff k)‖ * ‖y‖ ^ k ≤ 1 * ‖y‖ ^ k :=
          mul_le_mul_of_nonneg_right (by simpa using IsUltrametricDist.norm_intCast_le_one (Ql p) (P.coeff k)) (by positivity)
      _ = ‖y‖ ^ k := one_mul _
      _ < ‖y‖ ^ P.natDegree := pow_lt_pow_right₀ hc (Finset.mem_range.1 hk)
  rw [eq_neg_of_add_eq_zero_left hz, norm_neg, norm_pow] at hlt
  exact lt_irrefl _ hlt

lemma norm_int (ι : K →+* Ql p) (x : 𝓞 K) : ‖ι x‖ ≤ 1 :=
  norm_le_of_int (map_isIntegral_int ι (RingOfIntegers.isIntegral_coe x))

lemma norm_p : ‖(p : Ql p)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (Ql p)), norm_algebraMap', Padic.norm_p]

lemma norm_p_lt : ‖(p : Ql p)‖ < 1 := by
  rw [norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

def EmbeddingPrime₂ (ι : K →+* Ql p) : Ideal (𝓞 K) where
  carrier := {x | ‖ι x‖ < 1}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, map_add] at *
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  smul_mem' := by
    intro r x hx
    simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul, norm_mul] at *
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (norm_int ι r)) hx

lemma mem_embeddingPrime {ι : K →+* Ql p} {x : 𝓞 K} : x ∈ EmbeddingPrime₂ ι ↔ ‖ι x‖ < 1 := Iff.rfl

lemma embeddingPrime_isPrime (ι : K →+* Ql p) : (EmbeddingPrime₂ ι).IsPrime := by
  refine ⟨fun h => ?_, fun {a b} h => ?_⟩
  · have := mem_embeddingPrime.1 (show (1 : 𝓞 K) ∈ EmbeddingPrime₂ ι from h ▸ Submodule.mem_top)
    simp at this
  · simp only [mem_embeddingPrime, map_mul, norm_mul] at *
    by_contra hc
    push Not at hc
    nlinarith [hc.1, hc.2]

lemma natCast_mem_embeddingPrime (ι : K →+* Ql p) : (p : 𝓞 K) ∈ EmbeddingPrime₂ ι := by
  rw [mem_embeddingPrime]; simpa using norm_p_lt

lemma emb_ext {w : HeightOneSpectrum (𝓞 K)} (ι : K →+* Ql p) (hι : ∀ x : 𝓞 K, x ∈ w.asIdeal ↔ ‖ι x‖ < 1) :
    ∃ σ : w.adicCompletion K →+* Ql p, Continuous σ ∧ σ.comp (algebraMap K (w.adicCompletion K)) = ι := by
  let g : WithVal (w.valuation K) →+* Ql p := ι.comp (WithVal.equiv (w.valuation K)).toRingHom
  have hg : Continuous g := by
    refine continuous_of_continuousAt_zero g ?_
    rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (norm_p_lt (p := p))
    let c : WithVal (w.valuation K) := (WithVal.equiv (w.valuation K)).symm ((p : K) ^ k)
    have hc : (Valued.v : Valuation (WithVal (w.valuation K)) _).restrict c ≠ 0 := by
      simp [c, (Fact.out : p.Prime).ne_zero]
    filter_upwards [(Valued.isOpen_ball (WithVal (w.valuation K)) _).mem_nhds
      (show (0 : WithVal (w.valuation K)) ∈ {x | Valued.v.restrict x < Valued.v.restrict c} by
        simpa using zero_lt_iff.2 hc)] with x hx
    rw [dist_zero_right]
    refine lt_of_le_of_lt ?_ hk
    have hx' : w.valuation K (WithVal.equiv _ x) ≤ w.valuation K ((p : K) ^ k) := by
      exact ((Valuation.restrict_lt_iff _).1 hx).le
    have hp : ((p : K) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    obtain ⟨a, d, had⟩ := w.exists_primeCompl_mul_eq_of_integer (WithVal.equiv _ x / (p : K) ^ k) (by
      rw [map_div₀]; exact div_le_one_of_le₀ hx' zero_le')
    have e := congrArg (fun z => ‖ι z‖) had
    have hd : ‖ι (algebraMap (𝓞 K) K d)‖ = 1 :=
      le_antisymm (norm_int ι _) (not_lt.1 fun h => d.2 ((hι _).2 h))
    simp only [map_mul, map_div₀, map_pow, map_natCast, norm_mul, norm_div, norm_pow, hd, mul_one] at e
    change ‖ι (WithVal.equiv _ x)‖ ≤ _
    rw [div_eq_iff (pow_ne_zero _ (by rw [norm_p]; simp [(Fact.out : p.Prime).ne_zero]))] at e
    rw [e]
    exact mul_le_of_le_one_left (by positivity) (norm_int ι a)
  obtain ⟨s, hs⟩ : ∃ s : Finset K, Submodule.span ℚ (s : Set K) = ⊤ := Module.finite_def.1 inferInstance
  let E : IntermediateField ℚ_[p] (Ql p) := IntermediateField.adjoin ℚ_[p] (ι '' (s : Set K))
  have : FiniteDimensional ℚ_[p] E :=
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  have : CompleteSpace E := FiniteDimensional.complete ℚ_[p] E
  have hE : ∀ x, ι x ∈ E := by
    intro x
    refine Submodule.span_induction ?_ ?_ ?_ ?_ (show x ∈ Submodule.span ℚ (s : Set K) from hs ▸ Submodule.mem_top)
    · exact fun y hy => IntermediateField.subset_adjoin _ _ (Set.mem_image_of_mem _ hy)
    · simp
    · intro y z _ _ hy hz; rw [map_add]; exact add_mem hy hz
    · intro r y _ hy; rw [Rat.smul_def, map_mul, map_ratCast]
      exact mul_mem (SubfieldClass.ratCast_mem E r) hy
  let gE : WithVal (w.valuation K) →+* E := g.codRestrict E fun x => hE _
  have hgE : Continuous gE := hg.subtype_mk _
  refine ⟨(E.val.toRingHom.comp (UniformSpace.Completion.extensionHom gE hgE)).comp (HeightOneSpectrum.adicCompletion.equiv K w).toRingHom,
    (continuous_subtype_val.comp UniformSpace.Completion.continuous_extension).comp (HeightOneSpectrum.adicCompletion.continuous_toCompletion K w),
    RingHom.ext fun x => ?_⟩
  change ((UniformSpace.Completion.extensionHom gE hgE
    ((WithVal.equiv (w.valuation K)).symm x : (w.valuation K).Completion) : E) : Ql p) = _
  rw [UniformSpace.Completion.extensionHom_coe]
  rfl

end ArtinGaloisProofs.EigenvalueIntegrality
