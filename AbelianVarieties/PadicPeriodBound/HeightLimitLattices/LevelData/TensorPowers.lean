import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LevelData.FourierTruncation

open Finset Matrix
noncomputable section
namespace HeightLimitLattices.Dat
open MumfordTateTateForms
variable {n m k : ℕ} {S : Type} [CommRing S]

theorem tens_mul (g h : Matrix (Fin n) (Fin n) S) : tens m (g * h) = tens m g * tens m h := by
  ext w w'
  simp only [tens, Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ, prod_mul_distrib]
theorem tens_one : tens m (1 : Matrix (Fin n) (Fin n) S) = 1 := by
  ext w w'
  simp [tens, Matrix.one_apply, Finset.prod_ite_zero, funext_iff]
theorem tens_smul (c : S) (g : Matrix (Fin n) (Fin n) S) : tens m (c • g) = c ^ m • tens m g := by
  ext w w'
  simp [tens, prod_mul_distrib]

def pairs (k n : ℕ) : (Fin (2 * k) → Fin n) ≃ (Fin k → Fin n × Fin n) where
  toFun w j := (w (finProdFinEquiv (0, j)), w (finProdFinEquiv (1, j)))
  invFun v l := ![(v (finProdFinEquiv.symm l).2).1, (v (finProdFinEquiv.symm l).2).2] (finProdFinEquiv.symm l).1
  left_inv w := by
    funext l
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective l
    simp only [Equiv.symm_apply_apply]
    fin_cases i <;> rfl
  right_inv v := by
    funext j
    simp only [Equiv.symm_apply_apply]
    rfl
def pw (k : ℕ) (ψ : Matrix (Fin n) (Fin n) S) (w : Fin (2 * k) → Fin n) : S := ∏ j, ψ (pairs k n w j).1 (pairs k n w j).2

section Count
variable {P V : Type} [Group P] [Fintype P] (a : P → V → V) (h1 : ∀ v, a 1 v = v)
  (hm : ∀ p q v, a (p * q) v = a p (a q v)) (e : V) (H : Finset P) (hH : ∀ p, p ∈ H ↔ a p e = e)
include h1 hm hH
theorem count₀ {Γ : Type} [Fintype Γ] (f : P → Γ) (hf : ∀ p q, f p = f q → a p e = a q e) :
    Fintype.card P ≤ Fintype.card Γ * H.card := by
  classical
  rw [mul_comm]
  refine card_le_mul_card_image_of_maps_to (f := f) (s := univ) (t := univ) (fun _ _ => mem_univ _) _ fun b _ => ?_
  rcases (univ.filter fun p => f p = b).eq_empty_or_nonempty with h | ⟨q, hq⟩
  · simp [h]
  refine card_le_card_of_injOn (fun p => q⁻¹ * p) (fun p hp => ?_) fun _ _ _ _ h => mul_left_cancel h
  simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, mem_filter] at hp hq
  rw [mem_coe, hH, hm, hf p q (hp.trans hq.symm), ← hm, inv_mul_cancel, h1]
omit h1 in
theorem count₁ [DecidableEq P] {q : P} (hq : q ∉ H) : Fintype.card P ≤ 2 * Hᶜ.card := by
  have : H.card ≤ Hᶜ.card := card_le_card_of_injOn (fun p => q * p) (fun p hp => by
    rw [mem_coe, mem_compl, hH, hm, (hH p).1 hp, ← hH]; exact hq) fun _ _ _ _ h => mul_left_cancel h
  have := card_add_card_compl H
  omega
end Count

end HeightLimitLattices.Dat
