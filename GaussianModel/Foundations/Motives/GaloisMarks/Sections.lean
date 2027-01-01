import GaussianModel.Foundations.Motives.GaloisMarks.StripProfiles
import GaussianModel.Foundations.Motives.GaloisMarks.LatticeExpressions

noncomputable section
namespace GaussianFoundations.Motives.Marks
open GaussianFoundations.Flag MeasureTheory Set Real Filter Topology
open Integers (PrimePlace placesOver window log_prime_pos prime_pos weight_pos)
open Rules (IsOpenProfile mass comass)
open scoped BigOperators
variable {L : Lin} [World L] {X X' R : L.Sub Unit} {H a c τ Ω ξ ξ' : ℝ}

theorem trimmed_sup (h : Trimmed H X) (k : Trimmed H X') : Trimmed H (X ⊔ X') := ⟨Bdl.sup h.bdl k.bdl, fun {Y} b l => by
  have x := k.ht_sub_ht_inf_le_mul_exc b; have y := h.ht_sub_ht_inf_le_mul_exc (Bdl.sup k.bdl b)
  have u := ht_sup_add_inf k.bdl b; have v := ht_sup_add_inf h.bdl (Bdl.sup k.bdl b)
  simp only [exc, ← sup_assoc, sup_eq_left.2 l] at x y v; linarith⟩

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {G : Type} [Group G] [Fintype G] {w : ℕ} {Q T : ℝ → L.Sub Unit} {p : Nat.Primes}

namespace Setup
variable (A : Setup D G) (w)

def Zeros (U : Set Nat.Primes) (Ω ξ a : ℝ) (R : L.Sub Unit) : Prop :=
  ∀ g, Vanishes D U ((a - ((w : ℝ) ^ 7)⁻¹ / 2) * exp (ξ - A.t)) R (A.StripKernel w Ω ξ g)

structure Below (ξ₀ τ e : ℝ) (X : L.Sub Unit) : Prop where
  trimmed : Trimmed (w ^ 9 * exp (-A.t)) X
  le {Ω ξ : ℝ} : w ^ 5 ≤ Ω → Beyond Ω ξ → ξ₀ < ξ → 𝔼 g, exc X (A.StripKernel w Ω ξ g ⊔ A.Y ξ g τ) ≤ e * co G w (Ω ^ 2)⁻¹ (Ω ^ 5)⁻¹

end Setup
end GaussianFoundations.Motives.Marks
