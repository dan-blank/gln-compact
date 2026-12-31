import ZilberPink.Siegel.HeightBound.PunctureStatements
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open MvPolynomial (eval)

theorem exists_grid_point_eval_ne_zero {d : Type} [Fintype d] (D : MvPolynomial d ℂ) (hD : D ≠ 0) :
    ∃ o : d → ℕ, (∀ i, o i ≤ D.totalDegree) ∧ eval (fun i => (o i : ℂ)) D ≠ 0 := by
  classical
  by_contra hc
  refine hD (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset D
    (fun _ => (Finset.range (D.totalDegree + 1)).image (Nat.cast : ℕ → ℂ)) (fun i => ?_) fun x hx => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le (MvPolynomial.degreeOf_le_totalDegree D i)
  · choose o ho e using fun i => Finset.mem_image.1 (hx i)
    by_contra h0
    exact hc ⟨o, fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (ho i)), by rwa [funext e]⟩

theorem polynomial_le_pow_of_two_le (X Z : ℝ) (hX : 2 ≤ X) (hZ : Z = X ^ 3 + X + 8) :
    2 * X + 3 ≤ Z ∧ 2 * Z + 1 ≤ X ^ 14 ∧ X * (2 * Z + 2) + 3 ≤ X ^ 9 ∧ 2 * (X + 1) ^ 2 ≤ X ^ 5 ∧ X ^ 9 ≤ X ^ 14 := by
  have d : ∀ n : ℕ, 2 * X ^ n ≤ X ^ (n + 1) := fun n => by
    rw [pow_succ']; exact mul_le_mul_of_nonneg_right hX (by positivity)
  have d1 := d 1; have d2 := d 2; have d3 := d 3; have d4 := d 4; have d5 := d 5; have d6 := d 6
  have d7 := d 7; have d8 := d 8
  have e : X ^ 9 ≤ X ^ 14 := pow_le_pow_right₀ (by linarith) (by norm_num)
  norm_num at d1 d2 d3 d4 d5 d6 d7 d8
  have h7 : 2 * Z + 2 ≤ X ^ 7 := by linarith
  have h8 : X * (2 * Z + 2) ≤ X ^ 8 := by
    rw [pow_succ' X 7]; exact mul_le_mul_of_nonneg_left h7 (by linarith)
  refine ⟨by linarith, by linarith, by linarith, ?_, e⟩
  rw [add_sq]
  linarith

end SiegelZilberPink.SiegelHeightBound
