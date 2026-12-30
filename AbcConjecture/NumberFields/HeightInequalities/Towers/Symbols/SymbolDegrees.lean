module
public import AbcConjecture.NumberFields.TorusDescent.Saturation

@[expose] public section

noncomputable section
namespace AbcNumberFields.TorusTowers
open Polynomial

namespace SymbolDegrees

variable {σ : Type}

def CoeffDeg (e : ℕ) (p : (MvPolynomial σ ℚ)[X]) : Prop := ∀ i, (p.coeff i).totalDegree ≤ e

theorem CoeffDeg.mono {e e' : ℕ} {p : (MvPolynomial σ ℚ)[X]} (h : CoeffDeg e p) (he : e ≤ e') :
    CoeffDeg e' p := fun i => (h i).trans he

theorem coeffDeg_C {e : ℕ} {a : MvPolynomial σ ℚ} (ha : a.totalDegree ≤ e) : CoeffDeg e (C a) := by
  intro i
  rw [coeff_C]
  split_ifs
  · exact ha
  · simp

theorem CoeffDeg.add {e : ℕ} {p q : (MvPolynomial σ ℚ)[X]} (hp : CoeffDeg e p) (hq : CoeffDeg e q) :
    CoeffDeg e (p + q) := fun i => by
  rw [coeff_add]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hp i) (hq i))

theorem CoeffDeg.neg {e : ℕ} {p : (MvPolynomial σ ℚ)[X]} (hp : CoeffDeg e p) : CoeffDeg e (-p) :=
  fun i => by rw [coeff_neg, MvPolynomial.totalDegree_neg]; exact hp i

theorem CoeffDeg.sub {e : ℕ} {p q : (MvPolynomial σ ℚ)[X]} (hp : CoeffDeg e p) (hq : CoeffDeg e q) :
    CoeffDeg e (p - q) := by
  rw [sub_eq_add_neg]; exact hp.add hq.neg

theorem CoeffDeg.mul {e f : ℕ} {p q : (MvPolynomial σ ℚ)[X]} (hp : CoeffDeg e p) (hq : CoeffDeg f q) :
    CoeffDeg (e + f) (p * q) := fun i => by
  rw [coeff_mul]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hp _) (hq _))

theorem coeffDeg_prod {ι : Type} (s : Finset ι) {e : ℕ} (f : ι → (MvPolynomial σ ℚ)[X])
    (h : ∀ i ∈ s, CoeffDeg e (f i)) : CoeffDeg (s.card * e) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffDeg_C (σ := σ) (a := 1) (by simp)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, Nat.add_comm]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem CoeffDeg.pow {e : ℕ} {p : (MvPolynomial σ ℚ)[X]} (hp : CoeffDeg e p) (k : ℕ) :
    CoeffDeg (k * e) (p ^ k) := by
  simpa using coeffDeg_prod (Finset.range k) (fun _ => p) (fun _ _ => hp)


end SymbolDegrees
end AbcNumberFields.TorusTowers
