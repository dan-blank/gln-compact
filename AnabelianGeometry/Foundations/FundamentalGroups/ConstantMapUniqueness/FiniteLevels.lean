import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace FiniteSubfieldLevels

open Polynomial

variable {R : Type} [Field R] {p : ℕ} [Fact p.Prime] [CharP R p]

variable (R p) in
def lev (a : ℕ) : Subfield R := (iterateFrobenius R p a).eqLocusField (RingHom.id R)

theorem mem_lev {a : ℕ} {x : R} : x ∈ lev R p a ↔ x ^ (p ^ a) = x := by
  simp [lev, iterateFrobenius_def]

theorem card_lev [IsAlgClosed R] {a : ℕ} (ha : a ≠ 0) : Nat.card (lev R p a) = p ^ a := by
  classical
  have hp : p.Prime := Fact.out
  set P : R[X] := X ^ p ^ a - X with hP
  have hsep : P.Separable := galois_poly_separable p (p ^ a) (dvd_pow_self p ha)
  have hspl : (P.map (algebraMap R R)).Splits := IsAlgClosed.splits _
  have hc := card_rootSet_eq_natDegree (F := R) (K := R) hsep hspl
  have hdeg : P.natDegree = p ^ a := FiniteField.X_pow_card_pow_sub_X_natDegree_eq R ha hp.one_lt
  have hne : P ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hdeg; exact (pow_pos hp.pos a).ne' hdeg.symm
  have hset : ∀ x : R, x ∈ lev R p a ↔ x ∈ P.rootSet R := by
    intro x
    rw [mem_lev, mem_rootSet]
    refine ⟨fun h => ⟨hne, by simp [hP, h]⟩, fun h => ?_⟩
    have h2 := h.2
    simpa [hP, sub_eq_zero] using h2
  rw [← hdeg, ← hc, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight hset)

instance finite_lev [IsAlgClosed R] (a : ℕ) [NeZero a] : Finite (lev R p a) :=
  Nat.finite_of_card_ne_zero (by
    rw [card_lev (NeZero.ne a)]; exact (pow_pos (Fact.out : p.Prime).pos a).ne')

end FiniteSubfieldLevels
end G
end PadicSections
