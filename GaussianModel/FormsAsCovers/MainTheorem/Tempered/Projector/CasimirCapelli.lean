import GaussianModel.FormsAsCovers.MainTheorem.Tempered.Defs

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Leaf

open Infinity.Capelli Finset Polynomial

variable {n k : ℕ} {A B V : Type*} [Ring A] [Ring B]

theorem map_block {F} [FunLike F A B] [RingHomClass F A B] (f : F) (r : Matrix (Fin (k + 2)) (Fin (k + 2)) A) (t) : f (block r t) = block (r.map f) (f t) := by simp [block]

variable [Algebra ℂ A] [Algebra ℂ B] [AddCommGroup V] [Module ℂ V] {l r : Matrix (Fin (k + 2)) (Fin (k + 2)) A} {t : A}

theorem block_mem {S : Subalgebra ℂ A} (h : ∀ i j, r i j ∈ S) (m : t ∈ S) (q : ℂ[X]) : aeval (block r t) q ∈ S :=
  Algebra.adjoin_le (s := {block r t}) (Set.singleton_subset_iff.2 (sub_mem (mul_mem (sub_mem (h ..) m) (sub_mem (sub_mem (h ..) (one_mem _)) m)) (mul_mem (h ..) (h ..))))
    (aeval_mem_adjoin_singleton ℂ _)

theorem block_pair {S : Subalgebra ℂ (A × B)} {r' : Matrix _ _ B} {t'} (h : ∀ i j, (r i j, r' i j) ∈ S) (m : (t, t') ∈ S) (q : ℂ[X]) :
    (aeval (block r t) q, aeval (block r' t') q) ∈ S := aeval_prod_apply (block r t, block r' t') q ▸ block_mem (r := .of fun i j => (r i j, r' i j)) h m q

theorem tower (M : ℕ → A) (a : ℂ) (hr : ∀ j b c, r b c * M j = M j * r b c) (ht : ∀ j, t * M j = M j * t + (2⁻¹ : ℂ) • (a • M j - M (j + 1))) (Q : ℂ[X][X])
    (Z : Submodule ℂ A) (h : ∀ j c, M j * aeval (block r (t + algebraMap ℂ A ((a - c) / 2))) (Q.eval (C c)) ∈ Z) :
    (Q.sum fun j q => aeval (block r t) q * M j) ∈ Z := by
  let Θ : A[X] →ₗ[ℂ] A := lsum fun j => .mulLeft ℂ (M j)
  have val (j x) : Θ (monomial j x) = M j * x := by simp [Θ]
  let S : Subalgebra ℂ (A × A[X]) :=
    { carrier := {x | ∀ G, Θ (x.2 * G) = x.1 * Θ G}
      mul_mem' := fun a b G => by rw [Prod.snd_mul, mul_assoc, a, b, ← mul_assoc]; rfl
      add_mem' := fun a b G => by simp only [Prod.snd_add, Prod.fst_add, add_mul, map_add, a G, b G]
      algebraMap_mem' := fun c G => by simp only [Prod.algebraMap_apply, ← Algebra.smul_def, map_smul] }
  have key := block_pair (S := S) (r := r) (r' := r.map C) (t := t) (t' := C t + (2⁻¹ : ℂ) • (a • 1 - X))
    (fun b c G => G.induction_on' (fun _ _ x y => by simp only [mul_add, map_add, x, y]) fun j x => by simp [val, ← mul_assoc, hr])
    fun G => G.induction_on' (fun _ _ x y => by simp only [mul_add, map_add, x, y]) fun j x => by
      simp only [add_mul, sub_mul, smul_mul_assoc, one_mul, C_mul_monomial, X_mul_monomial, map_add, map_sub, map_smul, val, ← mul_assoc, ht]
  obtain ⟨G, eG⟩ : ∃ G, G = Q.sum fun j q => aeval (block (r.map C) (C t + (2⁻¹ : ℂ) • (a • 1 - X))) q * X ^ j := ⟨_, rfl⟩
  have ev (c : ℂ) : (G.sum fun i x => c ^ i • x) = aeval (block r (t + algebraMap ℂ A ((a - c) / 2))) (Q.eval (C c)) := by
    let f : A[X] →ₐ[ℂ] A := eval₂AlgHom (.id ℂ A) (algebraMap ℂ A c) fun x => (Algebra.commutes c x).symm
    have fC x : f (C x) = x := eval₂_C ..
    have fX : f X = algebraMap ℂ A c := eval₂_X ..
    refine Eq.trans (b := f G) (.symm <| eval₂_eq_sum.trans (by simp only [← map_pow, ← Algebra.commutes, Algebra.smul_def]; rfl)) ?_
    simp only [eG, eval_eq_sum, sum_def, map_sum, map_mul, ← aeval_algHom_apply, map_block, map_pow, fX, aeval_C, Matrix.map_map, Function.comp_def, fC, map_add, map_smul,
      map_sub f, map_one, Matrix.map_id']
    congr! 6; simp only [Algebra.algebraMap_eq_smul_one]; module
  have : (Q.sum fun j q => aeval (block r t) q * M j) = Θ G := by 
    simp only [eG, sum_def, map_sum]; exact sum_congr rfl fun _ _ => ((key _ _).trans (by simp [X_pow_eq_monomial, val])).symm
  refine this ▸ sum_mem fun j _ => by_contra fun no => ?_
  obtain ⟨f, ne, z⟩ := Z.exists_le_ker_of_notMem no
  have : (G.sum fun i x => monomial i (f (M j * x))) = 0 := Polynomial.funext fun c => by
    simpa [← ev, sum_def, eval_finsetSum, mul_sum, mul_comm] using z (h j c)
  exact ne (by simpa [sum_def, coeff_monomial, mem_support_iff.1 ‹j ∈ _›] using congrArg (coeff · j) this)

end FormsAsCovers.Summit.Tempered.Leaf
