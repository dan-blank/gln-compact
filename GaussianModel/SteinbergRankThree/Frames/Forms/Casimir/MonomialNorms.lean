import GaussianModel.SteinbergRankThree.Frames.Forms.Casimir.IntegralBases

noncomputable section
namespace SteinbergRankThree.Casimir
open scoped NNReal MatrixGroups
open Half Finset Function

variable [Datum] {ι : Type} [Fintype ι] {d : ι → ℕ} {γ : GL (Fin 3) ℚ_[ℓ]} {z : Hs}

def monoIn (γ : GL (Fin 3) ℚ_[ℓ]) (e : Mono d) (y : ι → Hs) : Cl := ∏ j, ∏ a, (y j).form (γ a) ^ (e j).1 a

theorem exists_point (o : (γ • z).Orth) {n} (c : TernaryMonomialExponent n → Cl) (e : TernaryMonomialExponent n) :
    ∃ y, spread z y = 1 ∧ ‖c e‖₊ * ‖∏ a, y.form (γ a) ^ e.1 a‖₊ ≤ ‖∑ f, c f * ∏ a, y.form (γ a) ^ f.1 a‖₊ := by
  obtain ⟨x, o', p, q, k⟩ := Hs.exists_orth (∑ f, .monomial (f.1 1) (.monomial (f.1 0) (c f))) ((γ • z).vec_ne_zero 0) ((γ • z).vec_ne_zero 1)
  obtain ⟨y, rfl⟩ := MulAction.surjective γ x
  have eq (i) : ‖(γ • y).vec i‖₊ = ‖(γ • z).vec i‖₊ := by fin_cases i; exacts [p, q, by simp]
  refine ⟨y, le_antisymm (spread_smul γ z y ▸ o.spread_le o' (by simp [eq])) (one_le_spread ..), ?_⟩
  have m (f : TernaryMonomialExponent n) : ∏ a, y.form (γ a) ^ f.1 a = (γ • y).vec 0 ^ f.1 0 * (γ • y).vec 1 ^ f.1 1 * y.factor γ ^ n := by
    have this (a) : y.form (γ a) = y.factor γ * (γ • y).vec a := by simp [Hs.vec_smul]
    simp only [this, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, f.2]; simp [Fin.prod_univ_three, mul_comm]
  specialize k (e.1 0) (e.1 1)
  simp only [Polynomial.finsetSum_coeff] at k
  rw [Fintype.sum_eq_single e fun f ne => ?_] at k
  · simp only [m, ← mul_assoc, ← sum_mul, nnnorm_mul]; gcongr ?_ * _
    simpa [Polynomial.evalEval, Polynomial.eval_finsetSum, eq] using k
  · simp only [Polynomial.coeff_monomial, apply_ite (Polynomial.coeff · (e.1 0)), Polynomial.coeff_zero, ite_eq_right_iff]
    refine fun a b => (ne (Subtype.ext (funext fun i => ?_))).elim
    have := f.2.trans e.2.symm; simp only [Fin.sum_univ_three] at this
    fin_cases i <;> simp <;> omega

theorem exists_points [DecidableEq ι] (o : (γ • z).Orth) (Q : Mono d → Cl) (e) :
    ∃ y : ι → Hs, (∀ j, spread z (y j) = 1) ∧ ‖Q e‖₊ * ‖monoIn γ e y‖₊ ≤ ‖∑ f, Q f * monoIn γ f y‖₊ := by
  obtain ⟨F, ap⟩ : ∃ F : MultilinearMap Cl (fun j => TernaryMonomialExponent (d j) → Cl) Cl, ∀ u, F u = ∑ f, Q f * ∏ j, u j (f j) :=
    ⟨∑ f, Q f • (MultilinearMap.mkPiAlgebra Cl ι Cl).compLinearMap fun j => .proj (f j), by simp⟩
  let v (j) (y : Hs) (f : TernaryMonomialExponent (d j)) := ∏ a, y.form (γ a) ^ f.1 a
  suffices ∀ s : Finset ι, ∃ y : ι → Hs, (∀ j, spread z (y j) = 1) ∧
      ‖Q e‖₊ * ∏ j ∈ s, ‖v j (y j) (e j)‖₊ ≤ ‖F fun j => if j ∈ s then v j (y j) else Pi.single (e j) 1‖₊ by
    simpa [ap, v, monoIn] using this univ
  refine Finset.induction ⟨fun _ => z, by simp, by simp [ap, Pi.single_apply, prod_boole, ← funext_iff]⟩ fun i s n ⟨y, p, k⟩ => ?_
  set u := fun j => if j ∈ s then v j (y j) else Pi.single (e j) 1
  obtain ⟨x, q, l⟩ := exists_point o (fun f => F.toLinearMap u i (Pi.single f 1)) (e i)
  refine ⟨update y i x, (forall_update_iff y fun _ y => spread z y = 1).2 ⟨q, fun j _ => p j⟩, le_trans ?_ (l.trans_eq (congrArg _ ?_))⟩
  · rw [MultilinearMap.toLinearMap_apply, (update_eq_self_iff (f := u)).2 (ite_eq_right n).symm, prod_insert n, update_self, ← mul_assoc, mul_right_comm]
    gcongr ?_ * _
    rwa [prod_congr rfl fun j m => by rw [update_of_ne (ne_of_mem_of_not_mem m n)]]
  · trans F.toLinearMap u i (∑ f, v i x f • Pi.single f 1)
    · simp only [map_sum, map_smul, smul_eq_mul, mul_comm, v]
    refine congrArg F (funext fun j => ?_)
    obtain rfl | ne := eq_or_ne j i
    exacts [by ext; simp [Pi.single_apply], by simp [ne, u]]

end SteinbergRankThree.Casimir
