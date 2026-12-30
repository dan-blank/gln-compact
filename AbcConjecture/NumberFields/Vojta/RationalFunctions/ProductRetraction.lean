module
public import AbcConjecture.NumberFields.Vojta.RationalFunctions.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Rational
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.SharpDiscriminant.Rat

namespace FamilyRetraction
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem mem_dLe_of_le {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : Jet K n ι} (h : A ∈ weightedDegreeLE p _ K ω x) (hxy : x ≤ y) :
    A ∈ weightedDegreeLE p _ K ω y := mem_dLe.2 fun a ha => (mem_dLe.1 h a ha).trans hxy

theorem prod_mem_dLe {ι α : Type} {ω : ι → ℝ} (s : Finset α) (A : α → Jet K n ι) (d : α → ℝ)
    (h : ∀ i ∈ s, A i ∈ weightedDegreeLE p _ K ω (d i)) : ∏ i ∈ s, A i ∈ weightedDegreeLE p _ K ω (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using dLe_pow (Submodule.zero_mem (weightedDegreeLE p (fun _ : ι => n) K ω 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact dLe_mul (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem prod_fin_mem_dLe {ι : Type} {ω : ι → ℝ} {a : ℕ} {γ : ℝ} (A : Fin a → Jet K n ι)
    (h : ∀ j, A j ∈ weightedDegreeLE p _ K ω γ) : ∏ j, A j ∈ weightedDegreeLE p _ K ω (a * γ) := by
  have := prod_mem_dLe Finset.univ A (fun _ => γ) fun j _ => h j
  rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this

theorem mul_mem_mul_dLe {ι : Type} {M : Submodule K (Jet K n ι)} {c c' : ℝ} {x y : Jet K n ι}
    (hx : x ∈ M * weightedDegreeLE p _ K 1 c) (hy : y ∈ weightedDegreeLE p _ K 1 c') : x * y ∈ M * weightedDegreeLE p _ K 1 (c + c') := by
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem m hm d hd =>
    rw [mul_assoc]
    exact Submodule.mul_mem_mul hm (dLe_mul hd hy)
  | add x _ z _ hx hz =>
    rw [add_mul]
    exact add_mem hx hz

theorem null₀_mul_dLe_mono {ι κ : Type} (r : Pt p κ (Jet K n ι)) {b k : ℕ} {c c' : ℝ} (hb : b ≤ k) (hc : c ≤ c') :
    null₀ p K n b r * weightedDegreeLE p _ K 1 c ≤ null₀ p K n k r * weightedDegreeLE p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h => mem_dLe_of_le h (by exact_mod_cast hb)))
    fun _ h => mem_dLe_of_le h hc

def coordinate {ι : Type} (l : ι) (j : ℕ) (h : j < n) : Var fun _ : ι => n := ⟨(l, j), h⟩

def towerBar (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : Jet K n ι :=
  (uni p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

def frobZero (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] : WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

theorem frobZero_apply {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    frobZero p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

theorem towerBar_mem {ι : Type} (hn : 0 < n) (l : ι) : towerBar p K n l ∈ weightedDegreeLE p _ K 1 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hu : (uni p (fun _ : ι => n) K l).coeff 0 = (X (coordinate l 0 hn) : Jet K n ι) := dif_pos hn
  rw [towerBar, hu, X_pow_eq_monomial]
  refine mem_dLe.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), deg, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [dv, coordinate, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp

omit [Fact p.Prime] in
theorem pull_uni_coeff {α β : Type} (a : α) (j : ℕ) :
    pull p K n (Sum.inl : α → α ⊕ β) ((uni p (fun _ : α => n) K a).coeff j) =
      (uni p (fun _ : α ⊕ β => n) K (.inl a)).coeff j := by
  by_cases h : j < n
  · have e : (uni p (fun _ : α => n) K a).coeff j = X (coordinate a j h) := dif_pos h
    rw [e, pull, ev, aeval_X]
    rfl
  · have e : (uni p (fun _ : α => n) K a).coeff j = 0 := dif_neg h
    have e' : (uni p (fun _ : α ⊕ β => n) K (.inl a)).coeff j = 0 := dif_neg h
    rw [e, e', map_zero]

theorem vanishes_prod_sub {α β : Type} {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    {a : ℕ} (P R : Fin a → Jet K n (α ⊕ β)) (g : Jet K n (α ⊕ β))
    (h : ∀ j, Vanishes p K n den num (P j - g * R j)) :
    Vanishes p K n den num (∏ j, P j - g ^ a * ∏ j, R j) := by
  intro S _ _ x h0 hrel
  have hj : ∀ j ∈ Finset.univ, ev K _ x (P j) = ev K _ x g * ev K _ x (R j) := fun j _ => by
    have := h j S x h0 hrel
    rwa [map_sub, map_mul, sub_eq_zero] at this
  rw [map_sub, map_mul, map_pow, map_prod, map_prod, Finset.prod_congr rfl hj, Finset.prod_mul_distrib, Fin.prod_const,
    sub_self]

theorem vanishes_pow_sub {α β : Type} {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    {Y Z : Jet K n (α ⊕ β)} (a : ℕ) (h : Vanishes p K n den num (Y - Z)) :
    Vanishes p K n den num (Y ^ a - Z ^ a) := by
  intro S _ _ x h0 hrel
  have := h S x h0 hrel
  rw [map_sub, sub_eq_zero] at this
  rw [map_sub, map_pow, map_pow, this, sub_self]

theorem xBar_eq_pull {α β : Type} (u : α) :
    xBar p K n (β := β) u = pull p K n Sum.inl (towerBar p K n u) := by
  rw [towerBar, map_pow, pull_uni_coeff]
  rfl

theorem denBar_eq_pull {α β : Type} (den : MvPolynomial α (WittVector p K)) :
    denBar p K n (β := β) den =
      pull p K n Sum.inl ((wittEval p K (uni p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1)) := by
  rw [map_pow, denBar]
  congr 1
  have hmap : (WittVector.map (pull p K n (Sum.inl : α → α ⊕ β)).toRingHom).comp
      (wittEval p K (uni p (fun _ : α => n) K)) = wittEval p K fun a => uni p (fun _ : α ⊕ β => n) K (.inl a) := by
    rw [wittEval, comp_eval₂Hom, wittEval]
    congr 1
    · ext c j
      simp [WittVector.map_coeff]
    · funext a
      refine WittVector.ext fun j => ?_
      rw [WittVector.map_coeff]
      exact pull_uni_coeff a j
  rw [← hmap, RingHom.comp_apply, WittVector.map_coeff]
  rfl

variable [CharP K p]

theorem denBar_mem_dLe {α β : Type} (hn : 0 < n) {den : MvPolynomial α (WittVector p K)} {N : ℕ}
    (hden : den.totalDegree ≤ N) : denBar p K n (β := β) den ∈ weightedDegreeLE p (fun _ : α ⊕ β => n) K 1 N := by
  have key : denBar p K n (β := β) den =
      ((frobZero p n (Jet K n (α ⊕ β))).comp (wittEval p K fun a => uni p (fun _ : α ⊕ β => n) K (.inl a))) den := rfl
  rw [key, wittEval, comp_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hc : ((frobZero p n (Jet K n (α ⊕ β))).comp (WittVector.map (algebraMap K (Jet K n (α ⊕ β))))) (den.coeff m) =
      algebraMap K (Jet K n (α ⊕ β)) ((den.coeff m).coeff 0 ^ p ^ (n - 1)) := by
    rw [RingHom.comp_apply, frobZero_apply, WittVector.map_coeff, map_pow]
  rw [hc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (mem_dLe_of_le (prod_mem_dLe _ _ (fun i => (m i : ℝ) * 1)
    fun i _ => dLe_pow (towerBar_mem (K := K) hn (Sum.inl i : α ⊕ β)) _) ?_)
  have := (le_totalDegree hm).trans hden
  simp only [mul_one]
  exact_mod_cast this

end FamilyRetraction

end AbcNumberFields.V.Rational
