import Functoriality.SmallRank.LFunctions.LocalFactors.LaurentEntire
import Functoriality.SmallRank.LFunctions.LocalFactors.ConeSum
open Matrix Filter
open scoped Matrix.Norms.Operator
namespace LocalFactorsTheory

lemma geo_summable {D : ℕ} (T : Matrix (Fin D) (Fin D) ℂ) (h : ∀ e ∈ spectrum ℂ T, ‖e‖ < 1) :
    Summable fun a : ℕ => ‖T ^ a‖ := by
  obtain ⟨B, B0, B1, hB⟩ : ∃ B : ℝ, 0 < B ∧ B < 1 ∧ ∀ e ∈ spectrum ℂ T, ‖e‖ ≤ B := by
    obtain ⟨x, hx, hm⟩ := ((T.finite_spectrum.image norm).insert (1 / 2)).exists_maximalFor id _
      (Set.insert_nonempty _ _)
    have le : ∀ y ∈ insert (1 / 2 : ℝ) (norm '' spectrum ℂ T), y ≤ x := fun y hy =>
      (le_total y x).elim id fun h' => hm hy h'
    refine ⟨x, by linarith [le _ (Set.mem_insert _ _)], ?_, fun e he => le _ (Or.inr ⟨e, he, rfl⟩)⟩
    rcases hx with rfl | ⟨e, he, rfl⟩
    · norm_num
    · exact h e he
  obtain ⟨C, hC⟩ := (Set.finite_range fun p : Fin D × Fin D => ‖T p.1 p.2‖).bddAbove
  obtain ⟨K, E, hK⟩ := matBound 1 D (max C B) B B0
  have s : Summable fun a : ℕ => (1 + (a : ℝ)) ^ E * B ^ a := by
    have := (summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one E (r := B)
      (by rwa [Real.norm_eq_abs, abs_of_pos B0]))
    refine (this.mul_right B⁻¹).congr fun k => ?_
    push_cast; field_simp; ring
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => ?_) (s.mul_left (D * K))
  have hb := hK (fun _ => T) (fun _ => B) (fun _ j k => le_max_of_le_left (hC ⟨(j, k), rfl⟩))
    (fun _ => ⟨le_rfl, le_max_right _ _⟩) (fun _ e he _ => hB e he) (fun _ => a)
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Fin.sum_univ_one, Fin.prod_univ_one] at hb
  rw [Matrix.linfty_opNorm_def]
  rcases isEmpty_or_nonempty (Fin D) with hD | ⟨⟨j₀⟩⟩
  · have : D = 0 := Nat.eq_zero_of_not_pos fun h => hD.elim ⟨0, h⟩
    subst this; simp
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨j₀, Finset.mem_univ _⟩
    fun i => ∑ j, ‖(T ^ a) i j‖₊
  rw [hj, NNReal.coe_sum]
  simpa [mul_assoc] using Finset.sum_le_card_nsmul Finset.univ (fun k => ‖(T ^ a) j k‖) _
    fun k _ => hb j k

lemma tuple_sum {A : Type} [NormedRing A] [CompleteSpace A] (n : ℕ) : ∀ f : Fin n → ℕ → A,
    (∀ i, Summable fun a => ‖f i a‖) →
    (Summable fun a : Fin n → ℕ => ‖(List.ofFn fun i => f i (a i)).prod‖) ∧
    ∑' a : Fin n → ℕ, (List.ofFn fun i => f i (a i)).prod = (List.ofFn fun i => ∑' a, f i a).prod := by
  induction n with
  | zero => intro f _; exact ⟨Summable.of_finite, by simp⟩
  | succ n ih =>
    intro f hf
    obtain ⟨h1, h2⟩ := ih (fun i => f i.succ) fun i => hf _
    refine ⟨(Fin.consEquiv fun _ => ℕ).summable_iff.1 ?_, ?_⟩
    · simpa [Function.comp_def, Fin.consEquiv] using (hf 0).mul_norm h1
    · rw [← (Fin.consEquiv fun _ => ℕ).tsum_eq, List.ofFn_succ, List.prod_cons, ← h2,
        tsum_mul_tsum_of_summable_norm (hf 0) h1]
      simp [Fin.consEquiv]

def LR (σ : Type) [Fintype σ] (q : ℝ) : Subring ((σ → ℂ) → ℂ) where
  carrier := {F | Laurent q F}
  mul_mem' := Laurent.mul
  one_mem' := Laurent.const 1
  add_mem' := Laurent.add
  zero_mem' := Laurent.const 0
  neg_mem' h := by simpa [Pi.neg_def] using (Laurent.const (-1)).mul h

lemma ofFn_smul {A : Type} [Ring A] [Algebra ℂ A] (n : ℕ) : ∀ (c : Fin n → ℂ) (S : Fin n → A),
    (List.ofFn fun i => c i • S i).prod = (∏ i, c i) • (List.ofFn S).prod := by
  induction n with
  | zero => simp
  | succ n ih => intro c S; simp [Fin.prod_univ_succ, ih, mul_smul, smul_comm (c 0)]

end LocalFactorsTheory
