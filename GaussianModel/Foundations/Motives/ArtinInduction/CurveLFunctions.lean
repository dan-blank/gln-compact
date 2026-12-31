import GaussianModel.Foundations.Motives.ArtinInduction.EulerProduct
import GaussianModel.Foundations.Motives.Arithmetic.FrobeniusInertia
import GaussianModel.Foundations.Statement.ExistenceOfCurves
import GaussianModel.Foundations.Integers.PrimeIntervals

noncomputable section
namespace GaussianFoundations.Motives
open Complex Filter Set Induction
variable {G : Type*} [Group G] [TopologicalSpace G] {χ : G → ℂ} {n : ℕ} {s : ℂ}

theorem IsRationalCharacter.eq_of_isConj (h : IsRationalCharacter χ) {a b : G} (c : IsConj a b) : χ a = χ b := by
  obtain ⟨g, rfl⟩ := isConj_iff.1 c
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨n, π, rfl⟩ := h; dsimp only; rw [map_mul π, Matrix.trace_mul_comm, ← map_mul, inv_mul_cancel_left]
  | zero => rfl
  | add _ _ _ _ x y => simp [x, y]
  | smul _ _ _ x => simp [x]

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {c : Curve D Z} {ℓ r : ℕ} [Fact ℓ.Prime]

end GaussianFoundations.Motives
