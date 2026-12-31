import Mathlib
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
section

open scoped Classical
open Polynomial Finset

noncomputable section
namespace DworkFamily.M.RootsOfUnityCharSum

section
variable {K : Type} [Field K] [IsAlgClosed K]

abbrev RootsOfUnityFinset₂ (K : Type) [Field K] (n : ℕ) : Finset K := nthRootsFinset n (1 : K)

omit [IsAlgClosed K] in
theorem mem_rootsOfUnityFinset {n : ℕ} (hn : 0 < n) {x : K} : x ∈ RootsOfUnityFinset₂ K n ↔ x ^ n = 1 := mem_nthRootsFinset hn 1

omit [IsAlgClosed K] in
theorem ne_zero_of_mem_rootsOfUnityFinset {n : ℕ} (hn : 0 < n) {x : K} (h : x ∈ RootsOfUnityFinset₂ K n) : x ≠ 0 := by
  rintro rfl
  have := (mem_rootsOfUnityFinset hn).1 h
  rw [zero_pow hn.ne'] at this
  exact zero_ne_one this

theorem exists_prim {n : ℕ} (hn : (n : K) ≠ 0) : ∃ ζ : K, IsPrimitiveRoot ζ n := by
  have : NeZero (n : K) := ⟨hn⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot K n

theorem card_rootsOfUnityFinset {n : ℕ} (hn : (n : K) ≠ 0) : (RootsOfUnityFinset₂ K n).card = n := by
  obtain ⟨ζ, h⟩ := exists_prim hn
  exact h.card_nthRootsFinset

end

section split
variable {K B : Type} [AddCommMonoid B]

theorem sum_pi_cons {n : ℕ} (A : Finset K) (f : (Fin (n + 1) → K) → B) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin (n + 1) => A), f x =
      ∑ a ∈ A, ∑ x ∈ Fintype.piFinset (fun _ : Fin n => A), f (Fin.cons a x) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun x => (x 0, Fin.tail x)) (fun p => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have := Fintype.mem_piFinset.1 hx
    simp only [mem_product, Fintype.mem_piFinset]
    exact ⟨this 0, fun i => this i.succ⟩
  · rintro ⟨a, x⟩ h
    obtain ⟨h1, h2⟩ := mem_product.1 h
    refine Fintype.mem_piFinset.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using h1
    · simpa using Fintype.mem_piFinset.1 h2 j
  · intro x _
    simp
  · rintro ⟨a, x⟩ _
    simp
  · intro x _
    simp

end split
end DworkFamily.M.RootsOfUnityCharSum
end
end
section

open scoped Classical
open Polynomial Finset

noncomputable section
namespace DworkFamily.M.RootsOfUnityCharSum

section
variable {K E : Type} [Field K] [Field E] {ρ : K → E} {Q : ℕ} {h : K} {M : ℕ}

variable [IsAlgClosed K]

theorem card_Hf (hN : ((M + 1 : ℕ) : K) ≠ 0) :
    ((Fintype.piFinset (fun _ : Fin (M + 1) => RootsOfUnityFinset₂ K (M + 1))).filter
      (fun ξ => ∏ k, ξ k = 1)).card = (M + 1) ^ M := by
  have hpos : 0 < M + 1 := Nat.succ_pos M
  rw [Finset.card_filter, sum_pi_cons, Finset.sum_comm]
  have : ∀ ξ ∈ Fintype.piFinset (fun _ : Fin M => RootsOfUnityFinset₂ K (M + 1)),
      ∑ a ∈ RootsOfUnityFinset₂ K (M + 1), (if ∏ k, (Fin.cons a ξ : Fin (M + 1) → K) k = 1 then 1 else 0) = 1 := by
    intro ξ hξ
    have hξ' := Fintype.mem_piFinset.1 hξ
    have hp1 : (∏ k, ξ k) ^ (M + 1) = 1 := by
      rw [← Finset.prod_pow]
      exact Finset.prod_eq_one fun i _ => (mem_rootsOfUnityFinset hpos).1 (hξ' i)
    have hp0 : ∏ k, ξ k ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => ne_zero_of_mem_rootsOfUnityFinset hpos (hξ' i)
    have hmem : (∏ k, ξ k)⁻¹ ∈ RootsOfUnityFinset₂ K (M + 1) := (mem_rootsOfUnityFinset hpos).2 (by rw [inv_pow, hp1, inv_one])
    rw [Finset.sum_eq_single_of_mem _ hmem]
    · simp [Fin.prod_univ_succ, hp0]
    · intro b _ hb
      rw [if_neg]
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      intro hc
      exact hb (eq_inv_of_mul_eq_one_left hc)
  rw [Finset.sum_congr rfl this, Finset.sum_const, Fintype.card_piFinset]
  simp [card_rootsOfUnityFinset hN]
end
end DworkFamily.M.RootsOfUnityCharSum
end
end
