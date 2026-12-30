module
public import AbcConjecture.NumberFields.Vojta.Taylor.Statement
public import AbcConjecture.Foundations.WittJets.WittPolynomials.HopfTaylorExpansion
public import AbcConjecture.Foundations.WittJets.WittPolynomials.Filtrations
public import AbcConjecture.Foundations.WittJets.WittPolynomials.WittTaylor.Basic
public import AbcConjecture.Preliminaries.WittJets.Carry
public import AbcConjecture.Preliminaries.WittJets.WeightFiltration

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Taylor
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.V.Types
open AbcNumberFields.SharpDiscriminant.Core (Model)

namespace TaylorExpansion

section Weight
variable (p : ℕ)

def levelWeight {ι : Type} {dep : ι → ℕ} (a : Mon dep) : ℤ :=
  Finsupp.weight (fun v : Var dep => (p : ℤ) ^ v.1.2) a

theorem levelWeight_add {ι : Type} {dep : ι → ℕ} (a b : Mon dep) :
    levelWeight p (a + b) = levelWeight p a + levelWeight p b := map_add _ _ _

theorem levelWeight_zero {ι : Type} {dep : ι → ℕ} : levelWeight p (0 : Mon dep) = 0 := map_zero _

variable [Fact p.Prime]

theorem deg_mul_pow {ι : Type} (n : ℕ) (a : Mon fun _ : ι => n) :
    deg p 1 a * (p : ℝ) ^ n = p * (levelWeight p a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [deg, levelWeight, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul, Finset.mul_sum,
    nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Pi.one_apply, one_mul, dv]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem deg_le_iff {ι : Type} {n : ℕ} (hn : 0 < n) (a : Mon fun _ : ι => n) (k : ℝ) :
    deg p 1 a ≤ k ↔ (levelWeight p a : ℝ) ≤ k * (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e := deg_mul_pow p n a
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ'] at e
  have e' : (levelWeight p a : ℝ) = deg p 1 a * (p : ℝ) ^ m :=
    mul_left_cancel₀ hp.ne' (by rw [← e]; ring)
  rw [Nat.add_sub_cancel, e']
  exact ⟨fun h => mul_le_mul_of_nonneg_right h (pow_pos hp m).le, fun h => le_of_mul_le_mul_right h (pow_pos hp m)⟩

theorem C_mem_dLe_zero {K ι : Type} [CommRing K] {dep : ι → ℕ} (c : K) : (C c : O K dep) ∈ weightedDegreeLE p dep K 1 0 := by
  classical
  rw [mem_dLe]
  intro a ha
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]; exact (map_zero _).le
  · exact absurd rfl ha
end Weight

section Filtration
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {Φ ι κ : Type} (n : ℕ) (N : ℝ)

def taylorSub (x : ℤ) : AddSubgroup (O (O (O K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  carrier := {G | ∀ J a, (G.coeff J).coeff a ∈ weightedDegreeLE p _ K 1 (N * deg p 1 J) ∧
    (x < levelWeight p a → (G.coeff J).coeff a = 0)}
  zero_mem' := fun J a => ⟨by simp, fun _ => by simp⟩
  add_mem' := fun {G H} hG hH J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add]; exact add_mem (hG J a).1 (hH J a).1
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, (hG J a).2 h, (hH J a).2 h, add_zero]
  neg_mem' := fun {G} hG J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [coeff_neg, coeff_neg]; exact neg_mem (hG J a).1
    · rw [coeff_neg, coeff_neg, (hG J a).2 h, neg_zero]

variable {p n N}

theorem C_C_mem {h : O K fun _ : Φ => n} (hh : h ∈ weightedDegreeLE p _ K 1 0) {x : ℤ} (hx : 0 ≤ x) :
    (C (C h) : O (O (O K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ taylorSub p n N x := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with hJ
  · rw [coeff_C]
    split_ifs with ha
    · subst hJ ha
      refine ⟨by simpa [deg] using hh, fun h => ?_⟩
      rw [levelWeight_zero] at h
      exact absurd hx (not_le.2 h)
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

theorem map_C_mem {P : O (O K fun _ : Φ => n) fun _ : κ => n} (hP : ∀ J, P.coeff J ∈ weightedDegreeLE p _ K 1 (N * deg p 1 J)) :
    (MvPolynomial.map C P : O (O (O K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ taylorSub p n N 0 := by
  classical
  intro J a
  rw [coeff_map, coeff_C]
  split_ifs with ha
  · subst ha
    exact ⟨hP J, fun h => absurd h (by rw [levelWeight_zero]; exact lt_irrefl 0)⟩
  · exact ⟨zero_mem _, fun _ => rfl⟩

theorem C_X_mem (v : Var fun _ : ι => n) :
    (C (X v) : O (O (O K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ taylorSub p n N ((p : ℤ) ^ v.1.2) := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with hJ
  · subst hJ
    rw [coeff_X]
    split_ifs with ha
    · exact ⟨by simpa [deg] using C_mem_dLe_zero p (1 : K),
        fun h => absurd h (by subst ha; simp [levelWeight, Finsupp.weight_single])⟩
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

variable (p n N) in
def taylorFil : WittJetsTheory.Fil (O (O (O K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  F := taylorSub p n N
  one := by simpa using C_C_mem (ι := ι) (κ := κ) (N := N) (C_mem_dLe_zero p (1 : K)) le_rfl
  mul := by
    classical
    intro x y G H hG hH J a
    rw [coeff_mul, coeff_sum]
    refine ⟨sum_mem fun q hq => ?_, fun h => Finset.sum_eq_zero fun q hq => ?_⟩
    · rw [coeff_mul]
      refine sum_mem fun r _ => ?_
      have hJ := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have := dLe_mul (hG q.1 r.1).1 (hH q.2 r.2).1
      rwa [← mul_add, ← deg_add, hJ] at this
    · rw [coeff_mul]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hr, levelWeight_add] at h
      rcases lt_or_ge x (levelWeight p r.1) with h1 | h1
      · rw [(hG q.1 r.1).2 h1, zero_mul]
      · rw [(hH q.2 r.2).2 (by linarith), mul_zero]

theorem taylorFil_mono : Monotone (taylorFil (K := K) (Φ := Φ) (ι := ι) (κ := κ) p n N).F :=
  fun _ _ hxy _ hG J a => ⟨(hG J a).1, fun h => (hG J a).2 (lt_of_le_of_lt hxy h)⟩

theorem taylorFil_alg (c : K) :
    algebraMap K (O (O (O K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c ∈ (taylorFil p n N).F 0 := by
  have : algebraMap K (O (O (O K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c = C (C (C c)) := rfl
  rw [this]
  exact C_C_mem (C_mem_dLe_zero p c) le_rfl

theorem pow_mem_zero {S : Type} [CommRing S] (Ψ : WittJetsTheory.Fil S) {a : S} (ha : a ∈ Ψ.F 0) (r : ℕ) : a ^ r ∈ Ψ.F 0 := by
  induction r with
  | zero => simpa using Ψ.one
  | succ r ih => simpa [pow_succ] using Ψ.mul ih ha
end Filtration

end TaylorExpansion
end AbcNumberFields.V.Taylor
