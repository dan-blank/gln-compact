import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Polynomial

def BivariateAeval {k Y : Type} [Field k] [Field Y] [Algebra k Y] (z y : Y) : k[X][X] →+* Y :=
  Polynomial.eval₂RingHom (Polynomial.aeval z).toRingHom y

section
variable {k Y : Type} [Field k] [Field Y] [Algebra k Y]

theorem bivariateAeval_X (z y : Y) : BivariateAeval (k := k) z y X = y := by
  simp [BivariateAeval]

theorem bivariateAeval_C_X (z y : Y) : BivariateAeval (k := k) z y (C X) = z := by
  simp [BivariateAeval]

theorem bivariateAeval_C (z y : Y) (g : k[X]) : BivariateAeval z y (C g) = aeval z g := by
  simp [BivariateAeval]

theorem bivariateAeval_CC (z y : Y) (c : k) :
    BivariateAeval z y (C (C c)) = algebraMap k Y c := by
  simp [BivariateAeval]

theorem mem_adjoin_pair_iff_exists_bivariateAeval (z y : Y) (x : Y) :
    x ∈ Algebra.adjoin k ({z, y} : Set Y) ↔ ∃ Q : k[X][X], BivariateAeval z y Q = x := by
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with h | h
      · exact ⟨C X, by rw [h]; exact bivariateAeval_C_X z y⟩
      · exact ⟨X, by rw [Set.mem_singleton_iff.mp h]; exact bivariateAeval_X z y⟩
    | algebraMap c => exact ⟨C (C c), bivariateAeval_CC z y c⟩
    | add a b _ _ hx hy =>
      obtain ⟨Q, rfl⟩ := hx; obtain ⟨R, rfl⟩ := hy; exact ⟨Q + R, map_add _ _ _⟩
    | mul a b _ _ hx hy =>
      obtain ⟨Q, rfl⟩ := hx; obtain ⟨R, rfl⟩ := hy; exact ⟨Q * R, map_mul _ _ _⟩
  · rintro ⟨Q, rfl⟩
    induction Q using Polynomial.induction_on' with
    | add Q R hQ hR => rw [map_add]; exact add_mem hQ hR
    | monomial n g =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, bivariateAeval_X, bivariateAeval_C]
      refine mul_mem ?_ (pow_mem (Algebra.subset_adjoin (by simp)) _)
      have hz : z ∈ Algebra.adjoin k ({z, y} : Set Y) := Algebra.subset_adjoin (by simp)
      exact Polynomial.aeval_mem_adjoin_singleton k z |> fun h =>
        (Algebra.adjoin_mono (by simp) : Algebra.adjoin k {z} ≤ Algebra.adjoin k ({z, y} : Set Y)) h

end

end G
end PadicSections
