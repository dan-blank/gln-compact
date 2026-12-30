import AbelianVarieties.MumfordTate.ThetaModels.Foundations.Constructible.Chow
import AbelianVarieties.MumfordTate.ThetaModels.Foundations.Galois.Embedding
import AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.Immersion
import AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.SymplecticChange

open Abc.Constructible Abc.Galois
namespace Abc.ThetaFunction

open Matrix MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ}

omit [DecidableEq n] in
theorem exists_isCompact_add_latticePoint : ∃ K : Set (RealVector n), IsCompact K ∧ ∀ a, ∃ x ∈ K,
    ∃ l, a = x + latticeVector l := by
  refine ⟨Metric.closedBall 0 1, isCompact_closedBall _ _, fun a =>
    ⟨(fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)), ?_,
      (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋), by ext i <;> simp [latticeVector]⟩⟩
  have k : ∀ x : ℝ, ‖Int.fract x‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg (Int.fract_nonneg x)]; exact (Int.fract_lt_one x).le
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
  exact ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => k _,
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => k _⟩

theorem holomorphicVector_eq_smul (h : IsPeriodMatrix Ω) (m : ℕ) (a : RealVector n) :
    holomorphicCoordinate m Ω (periodPoint Ω a) =
      (expPiI (m ^ 2 * (complexOfReal a.1 ⬝ᵥ periodPoint Ω a)))⁻¹ • thetaCoordinate m Ω a := by
  rw [h.thetaCoordinate_eq_smul_holomorphicCoordinate, smul_smul,
    inv_mul_cancel₀ (expPiI_ne_zero _), one_smul]

end Abc.ThetaFunction
