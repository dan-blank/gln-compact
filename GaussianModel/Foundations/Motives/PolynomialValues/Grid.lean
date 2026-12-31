import GaussianModel.Foundations.Motives.PolynomialValues.Codes

noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Places Set GaussianFoundations.Flag
open Integers (placesOver primesIn mem_primesIn)
open Rules (mass)
variable {L : Lin} [World L]

namespace Values

variable [Sheaves L] [Places L] [Averages L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {C : Curve D Z} {E : ℝ → L.Sub Unit} {X : L.Sub Unit}
  {r h ε M : ℝ}

theorem le_rampPairing_of_small_defect_centred {v : L.Place} {a b : ℝ} (p : 0 < a) (l : a ≤ b) (Y X : L.Sub Unit) :
    rk (redAt v b Y ⊓ redAt v b X) ≤ response v a (centred Y) (ind X) + rk Y * rk X := by
  have q := p.trans_le l
  obtain ⟨ρ, r⟩ := exists_ramps v q one_half_pos
  have sc : ((ind Y).shift (-(1 / 2))).LawSupportedIn (Icc (-(1 / 2)) (1 / 2)) := lawSupportedIn_Icc_iff.2 ⟨by simp [ind_apply], fun t l => by
    rw [shift_apply, ind_apply, ite_eq_right, ite_eq_right] <;> linarith⟩
  have le := rk_mono (inf_le_inf_right (redAt v _ X) (r.le (N := redAt v _ Y) sc fun τ m => le_sup_of_le_left ((redAt v _).mono (by
    rw [shift_apply, ind_apply]; split_ifs; exacts [le_top, le_rfl, by linarith [m.2]]))))
  have e := r.response X sc
  generalize rk (ρ _ ⊓ _) = u at *
  rw [show 2 * (1 / 2) * b = b by ring] at le
  rw [rampPairing_shift_left, mean_ind] at e
  rw [centred, rampPairing_shift_left, mean_ind]; linarith [rampPairing_anti v (ind Y) (ind X) p l]

variable [Averages.Quotients L] [PrimeWeights]

end Values
end GaussianFoundations.Motives
