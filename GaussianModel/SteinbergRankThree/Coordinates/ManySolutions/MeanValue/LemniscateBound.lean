import GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.MeanValue.SeparatedPoints
import GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.Length.Defs

noncomputable section

namespace SteinbergRankThree.Coordinates.Many.Mean
open Polynomial Finset Filter Half Matrix
open Maass (Scale)
open Real (exp)

variable [Datum] {σ : Scale} {α : Type} {ι κ : σ → Type} [∀ i, Fintype (ι i)] {𝕜 : Coef} {a : Cl} {f Q : Cl[X]} {D : ℕ} {ρ A : ℝ} {t : ℕ → Fin D → Cl}

def expand (a : Cl) : Cl[X] →ₐ[Cl] MvPolynomial Unit Cl := (MvPolynomial.uniqueAlgEquiv Cl Unit).symm.toAlgHom.comp (taylorAlgHom a)

@[simp] theorem expand_C (c) : expand a (C c) = .C c := (expand a).commutes c
@[simp] theorem expand_X : expand a X = .X () + .C a := by simp [expand]
theorem Points.first (h : Points D Q ρ A t) {n q d : ℕ} {c : ℝ} (p : 0 ≤ c) {f : Fin (q + 1) → Cl[X]} (deg : ∀ j, (f j).natDegree < (d + 1) * (D * n))
    {j} (z : ∀ k < j, f k = 0) (J : ∀ (i : Fin (q + 1 + d)) l, Jet (t i l) ρ n (c * ‖Q.eval (t i l)‖ ^ ((q + 1 + d) * n))
      (∑ k : Fin (q + 1), (X ^ (D * n)) ^ k.1 * (Q ^ n) ^ (q - k) * f k)) :
    Jet 0 ρ (D * n) (c * (A * ‖Q.eval 0‖) ^ n * ‖Q.eval 0‖ ^ (d * n)) (f j) := by
  have := h.one_le
  have H := h.hermite (f := ∑ k : Fin (q + 1), (X ^ (D * n)) ^ (k - j : ℕ) * (Q ^ n) ^ (q - (k - j)) * f k) (n := n) (k := q + 1 + d) p ?_ (fun i l => ?_) (D * n)
  · rw [← ((h.flat_zero.pow n).pow q).jet_mul h.pos]
    convert H.add h.pos (jet_of_dvd (f := -∑ k ∈ univ.erase j, (X ^ (D * n)) ^ (k - j : ℕ) * (Q ^ n) ^ (q - (k - j)) * f k) (by positivity) ?_) using 1
    · simp; ring
    · simp [mul_comm]
    · refine (dvd_sum fun k m => ?_).neg_right
      obtain l | l := (ne_of_mem_erase m).lt_or_gt
      · simp [z k l]
      · rw [C_0, sub_zero, mul_assoc]; exact (dvd_pow_self _ (by omega)).mul_right _
  · have := deg j
    rw [show n * ((q + 1 + d) * D) = q * (D * n) + (d + 1) * (D * n) by ring]
    refine (natDegree_sum_le_of_forall_le _ _ (n := q * (D * n) + ((d + 1) * (D * n) - 1)) fun k _ => ?_).trans_lt (by omega)
    refine natDegree_mul_le_of_le ?_ (Nat.le_sub_one_of_lt (deg k))
    grw [natDegree_mul_le]; simp only [natDegree_pow, natDegree_X, mul_one]
    grw [h.degree.le, mul_comm n, ← add_mul]; gcongr; omega
  · rw [← (((h.far i l).pow (D * n)).pow j).jet_mul h.pos]
    convert ((((h.flat i l).pow n).pow j).jet_mul h.pos).2 (J i l) using 1
    · simp [pow_mul, h.norm_eq]
    simp only [sum_mul]
    refine sum_congr rfl fun k _ => ?_
    obtain o | o := lt_or_ge k j
    · simp [z k o]
    obtain ⟨e, E⟩ := Nat.exists_eq_add_of_le o
    rw [show q - (k - j) = q - k + j by omega]; simp only [E, Nat.add_sub_cancel_left]; ring

end SteinbergRankThree.Coordinates.Many.Mean
