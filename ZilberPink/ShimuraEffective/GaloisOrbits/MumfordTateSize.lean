import ZilberPink.ShimuraEffective.Statement
import ZilberPink.ShimuraEffective.SizeBounds.Defs
import ZilberPink.Shimura.CanonicalModels.Statements
import ZilberPink.Shimura.GaloisOrbits.Statements
import ZilberPink.SiegelEffective.ScaleArithmetic
import ZilberPink.SiegelEffective.OptimalSubvarieties.Defs
import ZilberPink.UniversalFamily.Arithmetic.Part01
import ZilberPink.ShimuraEffective.GaloisOrbits.RationalSubspaceSize
import ZilberPink.Shimura.HermitianDomains.Chart
import ZilberPink.Shimura.CanonicalModels.SpanProjector

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.MumfordTateSizeEstimates.MumfordTateSize
open Matrix ShimuraZilberPink.L
open scoped ComplexOrder
open ShimuraZilberPink.GaloisOrbits.RationalSubspaceSize hiding Cut
open MumfordTateComplexity (zq)
open CanonicalModels.DomainSpanProjector (eq_zero_of_trace_mul_adjoint_eq_zero)

section
variable {n X : ℕ} {U : RationalSubspace₃ n} {μ : ℂ}
def IsMatrixEigenvalue₂ (B : SquareMatrix₁₁ n ℂ) (μ : ℂ) : Prop := ∃ v ≠ 0, B *ᵥ v = μ • v
theorem ev_iff {B : SquareMatrix₁₁ n ℂ} : IsMatrixEigenvalue₂ B μ ↔ B.charpoly.eval μ = 0 := by
  rw [eval_charpoly, ← exists_mulVec_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [sub_mulVec, sub_eq_zero, eq_comm, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec]
theorem ev_z {B : SquareMatrix₁₁ n ℤ} : IsMatrixEigenvalue₂ (B.map (algebraMap ℤ ℂ)) μ ↔ Polynomial.aeval μ B.charpoly = 0 := by
  rw [ev_iff, charpoly_map, Polynomial.eval_map_algebraMap]
theorem ev_le {B : SquareMatrix₁₁ n ℤ} (b : ∀ i j, |B i j| ≤ X) (h : IsMatrixEigenvalue₂ (B.map (algebraMap ℤ ℂ)) μ) : ‖μ‖ ≤ (n * X : ℕ) := by
  obtain ⟨v, v0, e⟩ := h
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 v0)
  rw [← norm_smul, ← e]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (X * ‖v‖) fun j _ =>
    (norm_mul_le _ _).trans (mul_le_mul ?_ (norm_le_pi_norm v j) (norm_nonneg _) X.cast_nonneg)).trans_eq (by simp [mul_assoc]))
  exact (Complex.norm_intCast _).trans_le (by exact_mod_cast b i j)
theorem trace_idempotent_mul_eq_sum_eigenvalues {e B : SquareMatrix₁₁ n ℂ} (i : e * e = e) (c : e * B = B * e) : ∃ τ : Fin n → ℂ, (e * B).trace = ∑ k, τ k ∧ ∀ k, τ k = 0 ∨ IsMatrixEigenvalue₂ B (τ k) := by
  classical
  let ε := (Fintype.equivFinOfCardEq ((Multiset.card_coe _).trans (IsAlgClosed.card_roots_eq_natDegree.trans
    ((charpoly_natDegree_eq_dim (e * B)).trans (Fintype.card_fin n))))).symm
  refine ⟨fun k => ε k, by rw [trace_eq_sum_roots_charpoly, Multiset.sum_eq_sum_coe]; exact (ε.sum_comp _).symm, fun k => or_iff_not_imp_left.2 fun z => ?_⟩
  obtain ⟨v, v0, h⟩ := ev_iff.2 (Polynomial.isRoot_of_mem_roots (Multiset.coe_mem (x := ε k)))
  have : e *ᵥ v = v := smul_right_injective _ z (by simp only [← mulVec_smul, ← h, mulVec_mulVec, ← mul_assoc, i])
  exact ⟨v, v0, by rw [← h, c, ← mulVec_mulVec, this]⟩
theorem ev_im {Q B : SquareMatrix₁₁ n ℝ} (h : Q.PosDef) (s : Bᵀ * Q = -(Q * B)) (e : IsMatrixEigenvalue₂ (B.map Complex.ofReal) μ) : μ.re = 0 := by
  obtain ⟨v, v0, e⟩ := e
  have k := congrArg (fun A => star v ⬝ᵥ Complex.ofRealHom.mapMatrix A *ᵥ v) s
  simp only [map_mul, map_neg, neg_mulVec, ← mulVec_mulVec, RingHom.mapMatrix_apply] at k
  rw [dotProduct_mulVec, show Bᵀ.map Complex.ofRealHom = (B.map Complex.ofReal)ᴴ from Matrix.ext fun _ _ => (Complex.conj_ofReal _).symm,
    ← star_mulVec, show B.map Complex.ofRealHom *ᵥ v = _ from e, e, star_smul, smul_dotProduct, mulVec_smul, dotProduct_neg, dotProduct_smul,
    ← neg_smul] at k
  have := congrArg Complex.re (smul_left_injective ℂ ((c_pos h).dotProduct_mulVec_pos v0).ne' k)
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at this
  linarith
open Polynomial IntermediateField in
theorem rel {ι : Type} [Fintype ι] {N Y : ℕ} (q : Fin n → ℤ[X]) (m : ∀ j, (q j).Monic ∧ (q j).natDegree ≤ N)
    (r : ∀ j (μ : ℂ), aeval μ (q j) = 0 → μ.re = 0 ∧ ‖μ‖ ≤ Y) (τ : Fin n × ι → ℂ) (z : ∀ p, aeval (τ p) (q p.1) = 0) : ∃ G : SquareMatrix₁₁ n ℤ,
      (∀ i j, |G i j| ≤ (N ^ (n * Fintype.card ι) * (Fintype.card ι * Y) ^ 2 : ℕ)) ∧ ∀ s : CoordVector n ℚ, ∑ j, s j • ∑ k, τ (j, k) = 0 ↔ s ᵥ* zq G = 0 := by
  classical
  have it : ∀ p, IsIntegral ℤ (τ p) := fun p => ⟨_, (m _).1, z p⟩
  have := finiteDimensional_adjoin (K := ℚ) (S := Set.range τ) (Set.forall_mem_range.2 fun p => (it p).tower_top)
  let t := fun p => (⟨τ p, subset_adjoin ℚ _ ⟨p, rfl⟩⟩ : adjoin ℚ (Set.range τ))
  have rt : ∀ (σ : _ →ₐ[ℚ] ℂ) p, aeval (σ (t p)) (q p.1) = 0 := fun σ p => (aeval_algHom_apply (σ.restrictScalars ℤ) _ _).trans (by
    rw [show aeval (t p) (q p.1) = 0 from Subtype.ext ((aeval_algHom_apply ((val _).restrictScalars ℤ) _ _).symm.trans (z p)), map_zero])
  have ia : ∀ j, IsIntegral ℤ (∑ k, t (j, k)) := fun j => .sum _ fun k _ => (isIntegral_algebraMap_iff (B := ℂ)).1 (it _)
  choose G g using fun j l => IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := ℚ) ((ia j).mul (ia l)))
  have nb : ∀ (σ : _ →ₐ[ℚ] ℂ) j, ‖σ (∑ k, t (j, k))‖ ≤ Fintype.card ι * Y := fun σ j => by
    rw [map_sum]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => (r _ _ (rt σ _)).2).trans_eq (nsmul_eq_mul ..))
  have cd : Fintype.card (adjoin ℚ (Set.range τ) →ₐ[ℚ] ℂ) ≤ N ^ (n * Fintype.card ι) :=
    (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun p : Fin n × ι => ((q p.1).aroots ℂ).toFinset) (fun σ p => σ (t p))
      (fun σ _ => Fintype.mem_piFinset.2 fun p => Multiset.mem_toFinset.2 (mem_aroots.2 ⟨(m _).1.ne_zero, rt σ p⟩))
      fun σ _ σ' _ e => adjoin_algHom_ext ℚ (by rintro _ ⟨p, rfl⟩; exact congrFun e p)).trans ((Fintype.card_piFinset _).trans_le
        ((Finset.prod_le_pow_card _ _ N fun p _ => (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
          (natDegree_map_le.trans (m _).2))).trans_eq (by simp)))
  have v : ∀ (s : CoordVector n ℚ) l, (s ᵥ* zq (of G)) l = Algebra.trace ℚ _ ((∑ j, s j • ∑ k, t (j, k)) * ∑ k, t (l, k)) := fun s l => by
    rw [Finset.sum_mul, map_sum, vecMul, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_mul_assoc, map_smul, ← g]; rfl
  refine ⟨of G, fun j l => ?_, fun s => ?_⟩
  · have e := trace_eq_sum_embeddings ℂ (K := ℚ) (x := (∑ k, t (j, k)) * ∑ k, t (l, k))
    have := ((congrArg norm e).trans_le (norm_sum_le _ _)).trans ((Finset.sum_le_card_nsmul _ _ _ fun σ _ => by
      rw [map_mul, norm_mul]; exact mul_le_mul (nb σ j) (nb σ l) (norm_nonneg _) (by positivity)).trans (nsmul_le_nsmul_left (by positivity) cd))
    rw [← g, eq_intCast, map_intCast, Complex.norm_intCast, nsmul_eq_mul, ← pow_two] at this
    exact_mod_cast this
  obtain ⟨x, e⟩ : ∃ x, x = ∑ j, s j • ∑ k, t (j, k) := ⟨_, rfl⟩
  rw [show ∑ j, s j • ∑ k, τ (j, k) = val _ x by simp only [e, map_sum, Rat.smul_def, map_mul, map_ratCast]; rfl]
  refine ⟨fun h => funext fun l => by rw [v, ← e, show x = 0 from Subtype.ext h, zero_mul, map_zero]; rfl, fun h => ?_⟩
  have a : ∀ σ : _ →ₐ[ℚ] ℂ, (σ x).re = 0 := fun σ => by simp [e, Rat.smul_def, fun j k => (r _ _ (rt σ (j, k))).1]
  have b := congrArg Complex.re (trace_eq_sum_embeddings ℂ (K := ℚ) (x := x * x))
  rw [congrArg (x * ·) e, Finset.mul_sum, map_sum, Finset.sum_eq_zero fun l _ => by
    rw [mul_smul_comm, map_smul, e, ← v, h]; exact smul_zero _, ← Finset.mul_sum, ← e] at b
  simp only [map_zero, Complex.zero_re, Complex.re_sum, map_mul, Complex.mul_re, a, mul_zero, zero_sub, Finset.sum_neg_distrib, zero_eq_neg] at b
  exact Complex.ext (a _) (mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).1 b _ (Finset.mem_univ _)))
theorem vm (s : CoordVector n ℚ) (A : SquareMatrix₁₁ n ℤ) : s ᵥ* zq A = ∑ j, s j • cz (A j) := funext fun _ => by rw [Finset.sum_apply]; rfl
theorem fam (h : GaloisOrbits.Spn U X) : ∃ A : SquareMatrix₁₁ n ℤ, (∀ i j, |A i j| ≤ X) ∧ (∀ i, cz (A i) ∈ U) ∧ ∀ x, x ∈ U ↔ ∃ s, s ᵥ* zq A = x := by
  obtain ⟨b, s, e, i⟩ := exists_linearIndependent ℚ {x ∈ U | ∃ a, x = cz a ∧ ∀ i, |a i| ≤ X}
  have := i.finite
  have := Fintype.ofFinite b
  obtain ⟨ε⟩ := Function.Embedding.nonempty_of_card_le (β := Fin n) (i.fintype_card_le_finrank.trans_eq (by simp))
  choose A a1 a2 a3 using fun j : Fin n => show ∃ a : CoordVector n ℤ, (∀ i, |a i| ≤ X) ∧ cz a ∈ U ∧ ∀ x, ε x = j → cz a = x by
    by_cases o : ∃ x, ε x = j
    · obtain ⟨x, rfl⟩ := o
      obtain ⟨m, a, r, k⟩ := s x.2
      exact ⟨a, k, r ▸ m, fun y c => ε.injective c ▸ r.symm⟩
    · exact ⟨0, by simp, (show 0 = cz 0 from funext fun _ => Int.cast_zero.symm) ▸ zero_mem U, fun x c => absurd ⟨x, c⟩ o⟩
  refine ⟨of A, a1, a2, fun x => ⟨fun m => ?_, fun ⟨s, r⟩ => r ▸ vm s _ ▸ sum_mem fun j _ => U.smul_mem _ (a2 j)⟩⟩
  simp only [vm]
  exact (Submodule.mem_span_range_iff_exists_fun ℚ).1 (Submodule.span_mono (fun y k => (Set.mem_range (f := fun j => cz (A j))).2 ⟨_, a3 _ ⟨y, k⟩ rfl⟩) (e.ge (h m)))
theorem sub {c : ℕ} (h : CutToSpanSizeExponent n c) : ∀ (T : RationalSubspace₃ n) (A G : SquareMatrix₁₁ n ℤ) (X Y : ℕ), (∀ i j, |A i j| ≤ X) → (∀ i j, |G i j| ≤ Y) → (∀ x ∈ T, ∃ s, s ᵥ* zq A = x) →
    (∀ s, s ᵥ* zq A ∈ T ↔ s ᵥ* zq G = 0) → GaloisOrbits.Spn T (n * ((Y + 2) ^ c * X)) := fun T A G X Y a g t e x m => by
  obtain ⟨s, rfl⟩ := t x m
  refine Submodule.mem_comap (f := (zq A).vecMulLinear).1 (ind (h (T.comap (zq A).vecMulLinear) Y ⟨.range Gᵀ, Set.forall_mem_range.2 fun j i => g i j,
    fun s => (e s).trans ⟨fun k => Set.forall_mem_range.2 (congrFun k), fun k => funext fun j => k _ ⟨j, rfl⟩⟩⟩) (fun b p q => ?_) m)
  exact Submodule.subset_span ⟨p, b ᵥ* A, funext fun i => ((Int.castRingHom ℚ).map_vecMul A b i).symm, fun i => bd q fun j => a j i⟩
end

variable {D : LieLatticeDatum} {U M : RationalSubspace₃ D.n} {y : CoordVector D.n ℝ}
end ShimuraZilberPink.MumfordTateSizeEstimates.MumfordTateSize
