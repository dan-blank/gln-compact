import Mathlib
import AnabelianGeometry.Foundations.Statements.CurveModels.Part08
noncomputable section
open Classical Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Ac OnK PicardTorsionBasis Fx)
theorem sub_one_mulVec_eq_zero_of_pow_eq_one {K : Type} [Field K] [CharZero K] {n : ℕ} (Z : Matrix (Fin n) (Fin n) K) {l : ℕ} (hl : 0 < l)
    (hZ : Z ^ l = 1) (x : Fin n → K) (h0 : (Z - 1) *ᵥ ((Z - 1) *ᵥ x) = 0) : (Z - 1) *ᵥ x = 0 := by
  set u := (Z - 1) *ᵥ x
  have hZu : Z *ᵥ u = u := by
    have := h0; rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at this; exact this
  have hpow : ∀ i : ℕ, (Z ^ i) *ᵥ u = u := by
    intro i; induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hZu, ih]
  have hS : (∑ i ∈ Finset.range l, Z ^ i) *ᵥ u = 0 := by
    rw [Matrix.mulVec_mulVec, geom_sum_mul, hZ, sub_self, Matrix.zero_mulVec]
  rw [Matrix.sum_mulVec, Finset.sum_congr rfl (fun i _ => hpow i), Finset.sum_const, Finset.card_range] at hS
  rcases smul_eq_zero.mp hS with h | h
  · omega
  · exact h

end PadicSections.G.LocalCurveModels
