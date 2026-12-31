module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.PolynomialClass
public import AbcConjecture.Foundations.WittJets.WittPolynomials.Elimination
import AbcConjecture.Foundations.WittJets.WittPolynomials.PowerLocus.MonomialFactors
public import AbcConjecture.Foundations.WittJets.WittPolynomials.PowerLocus.MonomialFactors

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials.DiagonalLocus
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {ω ω' : ι → ℝ} {γ γ' : ℝ} {Q R : O K dep}

theorem dLe_of_le (hω : ∀ l, ω l ≤ ω' l) (hγ : γ ≤ γ') (h : Q ∈ weightedDegreeLE p dep K ω' γ) : Q ∈ weightedDegreeLE p dep K ω γ' :=
  mem_dLe.2 fun a ha => ((deg_mono hω a).trans (mem_dLe.1 h a ha)).trans hγ

theorem dLe_of_dEq (h : Q ∈ dEq p dep K ω γ) : Q ∈ weightedDegreeLE p dep K ω γ :=
  mem_dLe.2 fun a ha => (mem_dEq.1 h a ha).le

theorem dGt_of_dGe (hγ : γ' < γ) (h : Q ∈ weightedDegreeGE p dep K ω γ) : Q ∈ weightedDegreeGT p dep K ω γ' :=
  mem_dGt.2 fun a ha => hγ.trans_le (mem_dGe.1 h a ha)

theorem X_mem_dEq (ω : ι → ℝ) (v : Var dep) : (X v : O K dep) ∈ dEq p dep K ω (ω v.1.1 * dv p v) :=
  mem_dEq.2 fun a ha => by
    have : a = Finsupp.single v 1 := by
      classical
      exact Finset.mem_singleton.1 (support_monomial_subset ha)
    simp [this, deg, Finsupp.weight_apply]

omit [Fact p.Prime] in
theorem deg_const (τ : ℝ) (a : Mon dep) : deg p (fun _ => τ) a = τ * deg p 1 a := by
  simp only [deg, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun v _ => by ring

variable [DecidableEq ι]

theorem towerIndicator_nonneg (T : Finset ι) (l : ι) : 0 ≤ towerIndicator T l := by
  unfold towerIndicator; split_ifs <;> norm_num

theorem towerIndicator_univ [Fintype ι] : towerIndicator (Finset.univ : Finset ι) = 1 := by
  funext l; simp [towerIndicator]

omit [Fact p.Prime] in
private theorem weight_cast (n : ℕ) (T : Finset ι) (a : Mon dep) :
    Finsupp.weight (fun v => (wtN p n T v : ℤ)) a = (Finsupp.weight (wtN p n T) a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]

omit [Fact p.Prime] in
private theorem weight_neg_cast (n : ℕ) (T : Finset ι) (a : Mon dep) :
    Finsupp.weight (fun v => -(wtN p n T v : ℤ)) a = -(Finsupp.weight (wtN p n T) a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]

theorem dLe_of_degFil {n : ℕ} (hn : ∀ l, dep l ≤ n) {T : Finset ι} {k : ℤ} (h : Q ∈ (degFil p dep K n T).F k) :
    Q ∈ weightedDegreeLE p dep K (towerIndicator T) (k * p / (p : ℝ) ^ n) := mem_dLe.2 fun a ha => by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 := WittJetsTheory.mem_filLe.1 h a ha
  rw [weight_cast] at h1
  have h2 : ((Finsupp.weight (wtN p n T) a : ℕ) : ℝ) ≤ k := by exact_mod_cast h1
  rw [le_div_iff₀ (pow_pos hp n), ← weight_natWeight_mul_eq_deg hn]
  exact mul_le_mul_of_nonneg_right h2 hp.le

theorem dGe_of_indFil {n : ℕ} (hn : ∀ l, dep l ≤ n) {T : Finset ι} {y : Pt p ι K} {k : ℤ}
    (h : Q ∈ (indFil dep K n T y).F (-k)) :
    tr dep K y Q ∈ weightedDegreeGE p dep K (towerIndicator T) (k * p / (p : ℝ) ^ n) := mem_dGe.2 fun a ha => by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 := WittJetsTheory.mem_filLe.1 h a ha
  rw [weight_neg_cast, neg_le_neg_iff] at h1
  have h2 : (k : ℝ) ≤ ((Finsupp.weight (wtN p n T) a : ℕ) : ℝ) := by exact_mod_cast h1
  rw [div_le_iff₀ (pow_pos hp n), ← weight_natWeight_mul_eq_deg hn]
  exact mul_le_mul_of_nonneg_right h2 hp.le

end AbcFoundations.WittJets.WittPolynomials.DiagonalLocus
