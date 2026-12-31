import Functoriality.SmallRank.HarmonicAnalysis.WeilRepresentation.GroupChunk
import Functoriality.SmallRank.PadicGroups.SmoothRepresentations.SchurLemmaHeisenberg
import Functoriality.SmallRank.RepresentationTheory.SchurFunctions.JacobiTrudi
import Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Four
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
theorem card_Hs (μ : Fin n → ℕ) : ((UpperTriangularResidueArrays v μ).card : ℝ) = ∏ a : Fin n, (qv v ^ (n - 1 - a)) ^ μ a := by
  classical
  simp only [UpperTriangularResidueArrays, Fintype.card_piFinset, Nat.cast_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp only [apply_ite Finset.card, Finset.card_singleton, Nat.cast_ite, (R_spec v _).1, Nat.cast_one]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, Finset.filter_lt_eq_Ioi, Fin.card_Ioi,
    ← pow_mul, ← pow_mul, mul_comm]
theorem sum_antidiagonalTuple_prod_pow_eq_HH (y : Fin n → ℂ) (k : ℕ) : ∑ μ ∈ Finset.Nat.antidiagonalTuple n k, ∏ a, y a ^ μ a = CompleteHomogeneousEval y k := by
  rw [CompleteHomogeneousEval, ← Finset.sum_coe_sort]
  refine (Fintype.sum_equiv ((Sym.equivNatSumOfFintype (Fin n) k).trans
    (Equiv.subtypeEquivRight fun μ => Finset.Nat.mem_antidiagonalTuple.symm)) _ _ fun s => ?_).symm
  rw [Finset.prod_multiset_map_count, Finset.prod_subset (Finset.subset_univ _) fun a _ ha => by
    rw [Multiset.count_eq_zero.2 (mt Multiset.mem_toFinset.2 ha), pow_zero]]
  rfl
theorem sum_translate_eq_card_mul_integral {X : Type} [AddCommGroup X] [Module ℂ X] {ξ : GL (Fin n) (Fv F v) → X} (h : FSmooth ξ) :
    ∃ (T : Finset (IntegralGLSubgroup v (Fin n))), T.Nonempty ∧ (∀ k ∈ IntegralGLSubgroup v (Fin n), rt k (∑ t ∈ T, rt t.1 ξ) = ∑ t ∈ T, rt t.1 ξ) ∧
      ∀ (L : (GL (Fin n) (Fv F v) → X) →ₗ[ℂ] ℂ) g, L (rt g (∑ t ∈ T, rt t.1 ξ)) =
        T.card * ∫ k : IntegralGLSubgroup v (Fin n), L (rt (g * k) ξ) ∂normalizedHaar _ Set.univ := by
  obtain ⟨T, h1, -, h2⟩ := integral_avg (μ := normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ) (J := (stab ξ).comap (IntegralGLSubgroup v _).subtype)
    (IsOpen.preimage continuous_subtype_val h)
  have k : ∀ (L : (GL (Fin n) (Fv F v) → X) →ₗ[ℂ] ℂ) g, L (rt g (∑ t ∈ T, rt t.1 ξ)) =
      T.card * ∫ k : IntegralGLSubgroup v (Fin n), L (rt (g * k) ξ) ∂normalizedHaar _ Set.univ := fun L g => by
    rw [h2 _ fun b j hj => by rw [Subgroup.coe_mul, ← mul_assoc, rightTranslate_mul₂, show rt j.1 ξ = ξ from hj], rightTranslate_sum, map_sum,
      Complex.real_smul, ← mul_assoc]
    simp [rightTranslate_rightTranslate, h1.card_pos.ne']
  refine ⟨T, h1, fun κ hκ => ?_, k⟩
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro L
  have := k L 1
  rw [rightTranslate_one₃] at this
  rw [map_sub, k, this, ← integral_mul_left_eq_self (fun k : IntegralGLSubgroup v (Fin n) => L (rt (1 * k) ξ)) ⟨κ, hκ⟩]
  simp
theorem hecke {ψ : AddChar (Fv F v) Circle} (𝔣 : Fam n v) {z : 𝔣.Z} {x : Fin n → ℂ} (hx : ∀ ξ ∈ 𝔣.InducedFamilySpace z, ∀ u, UniT u → ∀ μ g,
      ξ (u * tμ n v μ * g) = (∏ a, x a ^ μ a) • ξ g) (du : Bool) (k : ℕ) {W} (hW : W ∈ 𝔣.FamilyWhittakerModel ψ z) (hs : IsNormalizedSphericalGL W) :
    ∑ p ∈ HeckeIndexSet n v k, W (tw du (hM p.1 p.2)) =
      CompleteHomogeneousEval (fun a : Fin n => (qv v : ℂ) ^ (n - 1 - a) * if du then (x a.rev)⁻¹ else x a) k := by
  set lam := CompleteHomogeneousEval (fun a : Fin n => (qv v : ℂ) ^ (n - 1 - a) * if du then (x a.rev)⁻¹ else x a) k
  have tm : ∀ a b : GL (Fin n) (Fv F v), tw du (a * b) = tw du a * tw du b := fun a b => by
    cases du <;> simp [tw, starGL_mul]
  have tt : ∀ a : GL (Fin n) (Fv F v), tw du (tw du a) = a := fun a => by cases du <;> simp [tw]
  have tK : ∀ a ∈ IntegralGLSubgroup v (Fin n), tw du a ∈ IntegralGLSubgroup v (Fin n) := fun a h => by cases du <;> simpa [tw, starGL_mem_integralGLSubgroup] using h
  have eig : ∀ ξ ∈ 𝔣.InducedFamilySpace z, (∀ κ ∈ IntegralGLSubgroup v (Fin n), rt κ ξ = ξ) → ∑ p ∈ HeckeIndexSet n v k, rt (tw du (hM p.1 p.2)) ξ = lam • ξ :=
    fun ξ hξ hK => by
    have hK' : ∀ g, ∀ κ ∈ IntegralGLSubgroup v (Fin n), ξ (g * κ) = ξ g := fun g κ h => congrFun (hK κ h) g
    have e1 : ∑ p ∈ HeckeIndexSet n v k, ξ (tw du (hM p.1 p.2)) = lam • ξ 1 := by
      have : ∀ p : Σ _ : Fin n → ℕ, Fin n → Fin n → Fv F v, ξ (tw du (hM p.1 p.2)) =
          (∏ a, (if du then (x a.rev)⁻¹ else x a) ^ p.1 a) • ξ 1 := fun p => by
        cases du
        · simpa [tw, cst, hM] using hx ξ hξ (hU p.1 p.2) (uniT_uU _) (cst p.1) 1
        · have := hx ξ hξ _ (show UniT (hU p.1 p.2) from uniT_uU _).star (fun i => -cst p.1 i.rev) 1
          rw [← starGL_tμ, mul_one, ← starGL_mul, ← Equiv.prod_comp Fin.revPerm] at this
          simpa [tw, cst, hM] using this
      simp only [this]
      rw [← Finset.sum_smul, HeckeIndexSet, Finset.sum_sigma, show lam = _ from (sum_antidiagonalTuple_prod_pow_eq_HH _ _).symm]
      congr 1
      refine Finset.sum_congr rfl fun μ _ => ?_
      have := congrArg Complex.ofReal (card_Hs (v := v) μ)
      push_cast at this
      simp only [Finset.sum_const, nsmul_eq_mul, this, mul_pow, Finset.prod_mul_distrib]
    funext g
    obtain ⟨u, μ, κ, hκ, hu, rfl⟩ := iwasawa_GL g
    rw [Finset.sum_apply]
    simp only [rightTranslate_apply₂, mul_assoc _ κ, hx ξ hξ u hu, Pi.smul_apply]
    rw [← Finset.smul_sum, smul_comm, ← one_mul κ, hK' 1 κ hκ, ← e1, one_mul]
    congr 1
    simpa only [tm, tt] using sum_Tk_integral_mul_eq_sum (φ := fun g => ξ (tw du g)) (fun g κ h => by rw [tm, hK' _ _ (tK κ h)]) k (tK κ hκ)
  let A : (GL (Fin n) (Fv F v) → ℂ) → GL (Fin n) (Fv F v) → ℂ := fun W g =>
    ∫ k : IntegralGLSubgroup v (Fin n), W (g * k) ∂normalizedHaar _ Set.univ
  have ig : ∀ W ∈ 𝔣.FamilyWhittakerModel ψ z, ∀ g, Integrable (fun k : IntegralGLSubgroup v (Fin n) => W (g * k)) (normalizedHaar _ Set.univ) := fun W h g =>
    ((Fam.fSmooth_of_mem_whittakerModel h).isLocallyConstant.continuous.comp (by fun_prop)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have key : ∑ p ∈ HeckeIndexSet n v k, A W (tw du (hM p.1 p.2)) = lam * A W 1 := by
    clear hs
    induction hW using Submodule.span_induction with
    | mem W h =>
      obtain ⟨Λ, hΛ, ξ, hξ, rfl⟩ := h
      obtain ⟨T, t1, t2, t3⟩ := sum_translate_eq_card_mul_integral (Fam.smooth_of_mem_inducedFamilySpace hξ)
      have := congrArg Λ (eig _ (Submodule.sum_mem _ fun t _ => 𝔣.isRightInvariantSpace_inducedFamilySpace z _ ξ hξ) t2)
      rw [map_sum, map_smul, ← rightTranslate_one₃ (∑ t ∈ T, rt t.1 ξ)] at this
      simp only [rightTranslate_rightTranslate, mul_one, t3, ← Finset.mul_sum, smul_eq_mul, mul_left_comm lam] at this
      exact mul_left_cancel₀ (by exact_mod_cast t1.card_pos.ne') this
    | zero => simp [A]
    | add a b ha hb h1 h2 =>
      simp only [A, Pi.add_apply, integral_add (ig a ha _) (ig b hb _), Finset.sum_add_distrib, mul_add] at h1 h2 ⊢
      rw [h1, h2]
    | smul c a ha h1 =>
      simp only [A, Pi.smul_apply, smul_eq_mul, integral_const_mul, ← Finset.mul_sum] at h1 ⊢
      rw [h1]; ring
  have e : ∀ g, A W g = W g := fun g => by
    simp only [A, fun k : IntegralGLSubgroup v (Fin n) => show W (g * k) = W g from congrFun (hs.2 _ k.2) g]; simp
  simpa only [e, hs.1, mul_one] using key
end LocalHarmonicAnalysis.Four
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Four
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
variable [NeZero n]
def e0 (n : ℕ) [NeZero n] (k : ℕ) : Fin n → ℕ := Pi.single 0 k
end LocalHarmonicAnalysis.Four
end
end
