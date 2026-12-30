import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.MacaulayGrowth.HilbertFunctionOfMaximalGrowth
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.MacaulayGrowth.HilbertFunctionPolynomialBound
section
namespace FermatProofs.S_MvPolynomial_forall_finrank_piece_succ_eq_macaulayPow_of_finrank_piece_succ_eq_macaulayPow

set_option autoImplicit false

open MvPolynomial AlgebraicGeometry.HilbertFunctor

namespace MaximalGrowthPersistence

variable (n : ℕ)

attribute [local simp] FermatProofs.S_Finsupp_card_le_macaulayPow_card_of_forall_sub_single_mem.MacaulayClementsLindstromBound.mem_Mon

open FermatProofs.S_Finsupp_card_le_macaulayPow_card_of_forall_sub_single_mem.MacaulayClementsLindstromBound (Mon MonW)
theorem MonW_of_le {w : ℕ} (h : n + 1 ≤ w) (e : ℕ) : MonW n w e = Mon n e :=
  _root_.FermatProofs.S_MvPolynomial_exists_span_monomial_finrank_piece_eq_and_finrank_piece_succ_eq_macaulayPow.LexGrowth.MonW_of_le n h e

attribute [local simp] FermatProofs.S_MvPolynomial_exists_span_monomial_finrank_piece_eq_and_finrank_piece_succ_eq_macaulayPow.LexGrowth.var_apply

attribute [local simp] FermatProofs.S_MvPolynomial_exists_span_monomial_finrank_piece_eq_and_finrank_piece_succ_eq_macaulayPow.LexGrowth.degree_var

open FermatProofs.S_MvPolynomial_exists_span_monomial_finrank_piece_eq_and_finrank_piece_succ_eq_macaulayPow.LexGrowth (shift)
theorem shift_mono (j : ℕ) {B B' : Finset (Fin (n + 1) →₀ ℕ)} (hB : B ⊆ B') :
    shift n j B ⊆ shift n j B' := by
  unfold shift; split_ifs
  · exact Finset.map_subset_map.mpr hB
  · exact Finset.Subset.refl _

theorem MonW_succ {j : ℕ} (h : j < n + 1) (e : ℕ) :
    MonW n (j + 1) (e + 1) = MonW n j (e + 1) ∪ shift n j (MonW n (j + 1) e) :=
  _root_.FermatProofs.S_MvPolynomial_exists_span_monomial_finrank_piece_eq_and_finrank_piece_succ_eq_macaulayPow.LexGrowth.MonW_succ n h e

theorem disjoint_MonW_shift (j e : ℕ) (B : Finset (Fin (n + 1) →₀ ℕ)) :
    Disjoint (MonW n j e) (shift n j B) :=
  _root_.FermatProofs.S_MvPolynomial_exists_span_monomial_finrank_piece_eq_and_finrank_piece_succ_eq_macaulayPow.LexGrowth.disjoint_MonW_shift n j e B

open FermatProofs.S_Finsupp_card_le_macaulayPow_card_of_forall_sub_single_mem.MacaulayClementsLindstromBound (MonW_zero_right MonW_zero_succ)
open FermatProofs.S_MvPolynomial_exists_span_monomial_finrank_piece_eq_and_finrank_piece_succ_eq_macaulayPow.LexGrowth (card_shift)
theorem card_MonW : ∀ (w e : ℕ), w ≤ n + 1 → (MonW n w e).card = (w + e - 1).choose e
  | w, 0, _ => by simp [MonW_zero_right]
  | 0, e + 1, _ => by
      rw [MonW_zero_succ, Finset.card_empty, Nat.choose_eq_zero_of_lt (by omega)]
  | w + 1, e + 1, hw => by
      rw [MonW_succ n (by omega), Finset.card_union_of_disjoint (disjoint_MonW_shift n _ _ _),
        card_shift n (by omega), card_MonW w (e + 1) (by omega), card_MonW (w + 1) e hw,
        show w + 1 + (e + 1) - 1 = (w + e) + 1 by omega, Nat.choose_succ_succ',
        show w + (e + 1) - 1 = w + e by omega, show w + 1 + e - 1 = w + e by omega, add_comm]

theorem card_Mon (e : ℕ) : (Mon n e).card = (n + e).choose n := by
  rw [← MonW_of_le n le_rfl, card_MonW n (n + 1) e le_rfl, show n + 1 + e - 1 = n + e by omega,
    Nat.choose_symm_add]

open FermatProofs.S_MvPolynomial_exists_forall_eval_ne_zero_mem_of_mul_mem_and_finrank_piece_sup_eq_macaulayPow.GotzmannGenericLinearForm (macaulayPow_zero_right)
open FermatProofs.S_Nat_exists_forall_eq_macaulayPow_of_forall_le_macaulayPow.GotzNum (macaulayPow_succ rem top top_eq_of)
theorem macaulayPow_choose (δ : ℕ) :
    Nat.macaulayPow (δ + 1) ((n + (δ + 1)).choose n) = (n + (δ + 2)).choose n := by
  have ha : (n + (δ + 1)).choose n = (n + (δ + 1)).choose (δ + 1) := Nat.choose_symm_add
  have ht : top δ ((n + (δ + 1)).choose n) = n + (δ + 1) := by
    refine top_eq_of δ _ (n + (δ + 1)) (by rw [ha]) ?_
    rw [ha, Nat.choose_succ_succ' (n + (δ + 1)) δ]
    have : 0 < (n + (δ + 1)).choose δ := Nat.choose_pos (by omega)
    omega
  have hr : rem δ ((n + (δ + 1)).choose n) = 0 := by
    rw [rem, ht, ha, Nat.sub_self]
  rw [macaulayPow_succ, ht, hr, macaulayPow_zero_right, add_zero,
    show n + (δ + 1) + 1 = n + (δ + 2) by omega]
  exact Nat.choose_symm_add.symm

theorem finrank_piece_le (K : Type) [Field K] (J : Ideal (MvPolynomial (Fin (n + 1)) K)) (e : ℕ) :
    Module.finrank K (piece J e) ≤ (n + e).choose n :=
  _root_.FermatProofs.S_MvPolynomial_exists_forall_finrank_piece_succ_le_eval_and_exists_eq_eval.GotzmannNumberHomogeneousSpan.finrank_piece_le K J e

attribute [local instance] MvPolynomial.gradedAlgebra in

theorem homogeneousComponent_mem_of_span (K : Type) [Field K] (d : ℕ)
    (J : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hJ : ∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous d) ∧ J = Ideal.span s) :
    ∀ p ∈ J, ∀ i : ℕ, homogeneousComponent i p ∈ J :=
  _root_.FermatProofs.S_MvPolynomial_finrank_piece_add_two_eq_macaulayPow_of_finrank_piece_succ_eq_macaulayPow.GotzmannPersistenceStep.homogeneous_of_gen J hJ

end MaximalGrowthPersistence
p2m_reactivate "FermatProofs.S_MvPolynomial_forall_finrank_piece_succ_eq_macaulayPow_of_finrank_piece_succ_eq_macaulayPow.MaximalGrowthPersistence"

open FermatProofs.S_MvPolynomial_exists_forall_eval_ne_zero_mem_of_mul_mem_of_finrank_piece_succ_eq_macaulayPow.GotzmannRegularityMaximalGrowth.Mac (macaulayPow_mono)
open MaximalGrowthPersistence in

theorem _root_.MvPolynomial.forall_finrank_piece_succ_eq_macaulayPow_of_finrank_piece_succ_eq_macaulayPow
    (n m : ℕ) (hm : 1 ≤ m) (K : Type) [Field K] (J : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hJ : ∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous m) ∧ J = Ideal.span s)
    (hmax : Module.finrank K (piece J (m + 1)) = Nat.macaulayPow m (Module.finrank K (piece J m))) :
    ∀ e : ℕ, m ≤ e → Module.finrank K (piece J (e + 1)) = Nat.macaulayPow e (Module.finrank K (piece J e)) := by
  classical
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩

  let g : ℕ → ℕ := fun k => Nat.rec (Module.finrank K (piece J (m' + 1))) (fun k b => Nat.macaulayPow (m' + 1 + k) b) k
  have g_zero : g 0 = Module.finrank K (piece J (m' + 1)) := rfl
  have g_succ : ∀ k, g (k + 1) = Nat.macaulayPow (m' + 1 + k) (g k) := fun k => rfl
  let h : ℕ → ℕ := fun e => g (e - (m' + 1))
  have h_m : h (m' + 1) = Module.finrank K (piece J (m' + 1)) := by
    show g _ = _; rw [Nat.sub_self]; rfl
  have h_succ : ∀ e, m' + 1 ≤ e → h (e + 1) = Nat.macaulayPow e (h e) := by
    intro e he
    show g (e + 1 - (m' + 1)) = Nat.macaulayPow e (g (e - (m' + 1)))
    rw [show e + 1 - (m' + 1) = (e - (m' + 1)) + 1 by omega, g_succ, show m' + 1 + (e - (m' + 1)) = e by omega]

  have g_le : ∀ k, g k ≤ (n + (m' + 1 + k)).choose n := by
    intro k
    induction k with
    | zero => rw [g_zero, add_zero]; exact finrank_piece_le n K J _
    | succ k ih =>
      rw [g_succ]
      refine (macaulayPow_mono _ ih).trans ?_
      rw [show m' + 1 + k = (m' + k) + 1 by omega, macaulayPow_choose,
        show n + (m' + 1 + (k + 1)) = n + (m' + k + 2) by omega]
  have h_le : ∀ e, m' + 1 ≤ e → h e ≤ (n + e).choose n := by
    intro e he
    have := g_le (e - (m' + 1))
    rwa [show m' + 1 + (e - (m' + 1)) = e by omega] at this

  have key := MvPolynomial.finrank_piece_eq_of_maximal_growth n (m' + 1) h
    (fun e he K' _ J' hJ' hfin => by
      rw [h_succ e he, ← hfin]
      exact MvPolynomial.finrank_piece_succ_le_macaulayPow n e (by omega) K' J'
        (homogeneousComponent_mem_of_span n K' e J' hJ'))
    (fun e he => by
      obtain ⟨J', hJ', h1, h2⟩ :=
        MvPolynomial.exists_span_monomial_finrank_piece_eq_and_finrank_piece_succ_eq_macaulayPow n e (by omega)
          (h e) (h_le e he) K
      exact ⟨K, inferInstance, J', hJ', h1, by rw [h2, h_succ e he]⟩)
    K J hJ h_m.symm (by rw [h_succ _ le_rfl, h_m]; exact hmax)
  intro e he
  rw [key (e + 1) (by omega), key e he, h_succ e he]
end S_MvPolynomial_forall_finrank_piece_succ_eq_macaulayPow_of_finrank_piece_succ_eq_macaulayPow
end FermatProofs
end
