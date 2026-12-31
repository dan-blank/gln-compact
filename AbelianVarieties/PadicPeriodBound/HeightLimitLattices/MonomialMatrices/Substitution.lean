import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.MonomialMatrices.Statement
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.Finsupp.Multiset

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v
namespace Ta
set_option backward.isDefEq.respectTransparency false
open MvPolynomial
variable {V S S' : Type} [Fintype V] [CommRing S] [CommRing S'] {T : ℕ}

theorem expand (p : MvPolynomial V S) (h : ∀ d : V →₀ ℕ, T < d.degree → p.coeff d = 0) :
    p = ∑ d : Mon V T, monomial d.1 (p.coeff d.1) := by
  classical
  ext d
  rw [coeff_sum]
  by_cases hd : d.degree ≤ T
  · obtain ⟨d, rfl⟩ : ∃ d' : Mon V T, d'.1 = d := ⟨⟨d, hd⟩, rfl⟩
    rw [Finset.sum_eq_single d]
    · simp [coeff_monomial]
    · intro b _ hb
      rw [coeff_monomial, if_neg fun e => hb (Subtype.ext e)]
    · simp
  · rw [h d (not_le.1 hd)]
    exact (Finset.sum_eq_zero fun b _ => by rw [coeff_monomial, if_neg fun e => hd (by rw [← e]; exact b.2)]).symm

omit [Fintype V] in
theorem low {p : MvPolynomial V S} (h : p.totalDegree ≤ T) (d : V →₀ ℕ) (hd : T < d.degree) : p.coeff d = 0 :=
  coeff_eq_zero_of_totalDegree_lt (h.trans_lt hd)

theorem hom_expand {A : Type} [CommRing A] (f : S →+* A) (x : V → A) (p : MvPolynomial V S)
    (h : ∀ d : V →₀ ℕ, T < d.degree → p.coeff d = 0) :
    eval₂Hom f x p = ∑ d : Mon V T, (d.1.prod fun v k => x v ^ k) * f (p.coeff d.1) := by
  conv_lhs => rw [expand p h]
  rw [map_sum]
  exact Finset.sum_congr rfl fun d _ => by rw [eval₂Hom_monomial, mul_comm]

def sub (T : ℕ) (φ : V → MvPolynomial V S) : Matrix (Mon V T) (Mon V T) S := fun d e =>
  (e.1.prod fun v k => φ v ^ k : MvPolynomial _ S).coeff d.1
section Rep
variable {A N : Type} [NormedCommRing N] [CommRing A] [Algebra N A]
def Rep (N : Type) [NormedCommRing N] [Algebra N A] (Mo : Set A) (p : A) (B : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → N) (m : ι → A), (∀ i, m i ∈ Mo) ∧ p = ∑ i, c i • m i ∧ ∑ i, ‖c i‖ ≤ B
theorem Rep.mul {Mo Mo' Mo'' : Set A} {p q B B'} (h : Rep N Mo p B) (h' : Rep N Mo' q B')
    (hm : ∀ x ∈ Mo, ∀ y ∈ Mo', x * y ∈ Mo'') : Rep N Mo'' (p * q) (B * B') := by
  obtain ⟨ι, _, c, m, a, rfl, b⟩ := h
  obtain ⟨ι', _, c', m', a', rfl, b'⟩ := h'
  refine ⟨ι × ι', inferInstance, fun i => c i.1 * c' i.2, fun i => m i.1 * m' i.2, fun i => hm _ (a _) _ (a' _), ?_, ?_⟩
  · rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    simp only [smul_mul_smul_comm]
  · have n0 : 0 ≤ ∑ i, ‖c i‖ := by positivity
    refine le_trans ?_ (mul_le_mul b b' (by positivity) (n0.trans b))
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => norm_mul_le _ _
theorem Rep.pw [NormOneClass N] {V : Type} (Mo : ℕ → Set A) (h1 : 1 ∈ Mo 0) (hm : ∀ a b, ∀ x ∈ Mo a, ∀ y ∈ Mo b, x * y ∈ Mo (a + b))
    {φ : V → A} {B : ℝ} (h : ∀ v, Rep N (Mo 1) (φ v) B) (e : V →₀ ℕ) :
    Rep N (Mo e.degree) (e.prod fun v k => φ v ^ k) (B ^ e.degree) := by
  have one : Rep N (Mo 0) 1 1 := ⟨Unit, inferInstance, fun _ => 1, fun _ => 1, fun _ => h1, by simp, by simp⟩
  have pow : ∀ v k, Rep N (Mo k) (φ v ^ k) (B ^ k) := fun v k => by
    induction k with
    | zero => simpa using one
    | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul (h v) (hm _ _)
  induction e using Finsupp.induction_linear with
  | zero => simpa using one
  | add f g a b =>
    rw [Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _), map_add, pow_add]
    exact a.mul b (hm _ _)
  | single v k => simpa using pow v k
end Rep

theorem unit (F : Type) [Field F] (h : ∀ k : ℕ, 0 < k → k ≤ T → (k : F) ≠ 0) : IsUnit (evM T (ptM (V := V) F)) := by
  classical
  let p : Mon V T → MvPolynomial V F := fun e => ∏ v, ∏ i ∈ Finset.range (e.1 v), (X v - C (i : F))
  have dp : ∀ e, (p e).totalDegree ≤ T := fun e => by
    refine (totalDegree_finset_prod _ _).trans (le_trans ?_ e.2)
    rw [Finsupp.degree_eq_sum]
    refine Finset.sum_le_sum fun v _ => (totalDegree_finset_prod _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => (totalDegree_sub _ _).trans ?_).trans (by simp)
    rw [totalDegree_C, totalDegree_X]; rfl
  let D : Matrix (Mon V T) (Mon V T) F := fun d e => (p e).coeff d.1
  have hD : ∀ s e, (evM T (ptM (V := V) F) * D : Matrix (Mon V T) (Mon V T) F) s e = ∏ v, ∏ i ∈ Finset.range (e.1 v), ((s.1 v : F) - i) := fun s e => by
    have := hom_expand (RingHom.id F) (ptM F s) _ (low (dp e))
    refine Eq.trans this.symm ?_
    simp [p, map_prod, ptM]
  have : IsUnit (evM T (ptM (V := V) F) * D : Matrix (Mon V T) (Mon V T) F) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    refine (injective_iff_map_eq_zero (Matrix.mulVecLin _)).2 fun c hc => ?_
    have : ∀ n, ∀ s : Mon V T, s.1.degree = n → c s = 0 := fun n => by
      induction n using Nat.strong_induction_on with
      | _ n ih =>
      intro s hs
      have e := congrFun hc s
      change ∑ e, _ * c e = 0 at e
      rw [Finset.sum_eq_single s] at e
      · refine (mul_eq_zero.1 e).resolve_left ?_
        rw [hD]
        refine Finset.prod_ne_zero_iff.2 fun v _ => Finset.prod_ne_zero_iff.2 fun i hi => ?_
        have hi := Finset.mem_range.1 hi
        have := (Finsupp.le_degree v s.1).trans s.2
        rw [← Nat.cast_sub hi.le]
        exact h _ (by omega) (by omega)
      · intro b _ hb
        by_cases l : ∀ v, b.1 v ≤ s.1 v
        · rw [ih _ _ b rfl, mul_zero]
          rw [← hs, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
          refine Finset.sum_lt_sum (fun v _ => l v) ?_
          by_contra! k
          exact hb (Subtype.ext (Finsupp.ext fun v => le_antisymm (l v) (k v (Finset.mem_univ _))))
        · push Not at l
          obtain ⟨v, hv⟩ := l
          rw [hD, Finset.prod_eq_zero (Finset.mem_univ v) (Finset.prod_eq_zero (Finset.mem_range.2 hv) (sub_self _)), zero_mul]
      · simp
    exact funext fun s => this _ s rfl
  rw [Matrix.isUnit_iff_isUnit_det] at this ⊢
  rw [Matrix.det_mul] at this
  exact isUnit_of_mul_isUnit_left this

end Ta
end HeightLimitLattices
