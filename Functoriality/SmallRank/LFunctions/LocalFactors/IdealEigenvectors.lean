import Functoriality.SmallRank.LFunctions.LocalFactors.Statement
import Functoriality.SmallRank.LFunctions.LocalFactors.TubeRationality
section
open Set
namespace LocalFactorsTheory

lemma abel (n : ℕ) : ∀ (d H : Fin n → ℝ) (c : ℝ), Antitone H →
    (∀ i, ∑ j, (if j ≤ i then d j else 0) ≤ 0) → (∀ i, c ≤ H i) → ∑ j, d j * H j ≤ c * ∑ j, d j := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro d H c hH hd hc
    have h1 := ih (fun j => d j.castSucc) (fun j => H j.castSucc) (H (Fin.last n))
      (fun a b h => hH (by simpa)) (fun i => by
        simpa [Fin.sum_univ_castSucc, (Fin.castSucc_lt_last i).not_ge] using hd i.castSucc)
      fun i => hH (Fin.le_last _)
    have h2 := hd (Fin.last n)
    simp only [Fin.le_last, if_true] at h2
    have h3 := mul_le_mul_of_nonpos_right (hc (Fin.last n)) h2
    simp only [Fin.sum_univ_castSucc] at *
    linarith

end LocalFactorsTheory
end
section
open Complex Set Filter Topology MvPolynomial
namespace LocalFactorsTheory

theorem sepConst : SepConst := by
  intro ι _ σ q hq a b hb Y hY h
  classical
  have hP := hY (∏ v, rename (Sigma.mk v) (a v) - ∏ v, rename (Sigma.mk v) (b v)) fun y hy s => by
    refine congrFun (Continuous.ext_on ((h y hy).dense_compl ℂ) (g := fun _ => 0)
      (f := fun s => eval (fun j : Σ v, σ v => (q j.1 : ℂ) ^ (y j.1 j.2 + s)) _)
      ((MvPolynomial.continuous_eval _).comp (continuous_pi fun j =>
        (q_cont (hq j.1)).comp (by fun_prop))) continuous_const fun s hs => ?_) s
    obtain ⟨w, hw, h1⟩ := not_not.1 hs
    have : ∀ v, eval (powerPoint (q v) fun i => y v i + s) (a v) =
        w v * eval (powerPoint (q v) fun i => y v i + s) (b v) := fun v => by
      obtain ⟨a', b', e, h0, hw⟩ := hw v
      have := congrArg (eval (powerPoint (q v) fun i => y v i + s)) e
      rw [map_mul, map_mul] at this
      rw [hw, div_mul_eq_mul_div, eq_div_iff h0, this]
    simp only [map_sub, map_prod, eval_rename]
    change ∏ v, eval (powerPoint (q v) fun i => y v i + s) (a v) -
      ∏ v, eval (powerPoint (q v) fun i => y v i + s) (b v) = 0
    simp only [this, Finset.prod_mul_distrib, h1, one_mul, sub_self]
  have hx : ∀ x : ∀ v, σ v → ℂ, ∏ v, eval (x v) (a v) = ∏ v, eval (x v) (b v) := fun x => by
    have := congrArg (eval fun j : Σ v, σ v => x j.1 j.2) hP
    simp only [map_sub, map_prod, eval_rename, map_zero] at this
    exact sub_eq_zero.1 this
  have : ∀ v, ∃ x, eval x (b v) ≠ 0 := fun v => by
    by_contra h; push Not at h; exact hb v (MvPolynomial.funext fun x => by simp [h])
  choose x₀ h₀ using this
  have hB : ∏ v, eval (x₀ v) (b v) ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => h₀ v
  have hA : ∀ v, eval (x₀ v) (a v) ≠ 0 := fun v =>
    Finset.prod_ne_zero_iff.1 (hx x₀ ▸ hB) v (Finset.mem_univ v)
  refine ⟨fun v => eval (x₀ v) (a v) / eval (x₀ v) (b v), fun v => MvPolynomial.funext fun x => ?_,
    by rw [Finset.prod_div_distrib, hx, div_self hB]⟩
  have key : ∀ x, eval x (a v) * ∏ w ∈ Finset.univ.erase v, eval (x₀ w) (a w) =
      eval x (b v) * ∏ w ∈ Finset.univ.erase v, eval (x₀ w) (b w) := fun x => by
    have := hx (Function.update x₀ v x)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ v), Function.update_self] at this
    convert this using 2 <;> exact Finset.prod_congr rfl fun w hw => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]
  have hA' : ∏ w ∈ Finset.univ.erase v, eval (x₀ w) (a w) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun w _ => hA w
  rw [map_mul, eval_C, div_mul_eq_mul_div, eq_div_iff (h₀ v)]
  exact mul_right_cancel₀ hA' (by
    linear_combination eval (x₀ v) (b v) * key x - eval x (b v) * key (x₀ v))

theorem compIndep : CompIndep := by
  intro V _ Comp sc c S₀ hsc hun h
  classical
  choose x₀ h₀ using hsc
  have ind : ∀ v x, c v x = c v (x₀ v) := fun v x => by
    obtain ⟨u, hu⟩ := exists_ne v
    have sub : S₀ ⊆ insert v (insert u S₀) :=
      (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
    have mv : v ∈ insert v (insert u S₀) := by simp
    have h1 := h _ sub x₀ ⟨u, by simp, h₀ u⟩
    have h2 := h _ sub (Function.update x₀ v x) ⟨u, by simp, by
      rw [Function.update_of_ne hu]; exact h₀ u⟩
    rw [← Finset.mul_prod_erase _ _ mv] at h1 h2
    rw [Function.update_self, Finset.prod_congr rfl fun w hw => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]] at h2
    exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h1) (h2.trans h1.symm)
  have un : ∀ v ∉ S₀, c v (x₀ v) = 1 := fun v hv => by
    obtain ⟨x, hx⟩ := hun v hv; rw [← ind v x, hx]
  refine ⟨fun v => c v (x₀ v), ind, un, ?_⟩
  obtain ⟨u⟩ : Nonempty V := inferInstance
  have := h (insert u S₀) (Finset.subset_insert _ _) x₀ ⟨u, by simp, h₀ u⟩
  rwa [Finset.prod_insert_of_eq_one_if_notMem (un u)] at this

end LocalFactorsTheory
end
