import ZilberPink.Siegel.HeightBound.Endomorphisms.TensorBounds
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open MvPolynomial (eval)
open SiegelZilberPink.SiegelHeightBound.G

theorem exists_constant_on_large_finset {κ : Type} [Fintype κ] [DecidableEq κ] (J : ℕ) (v : ℕ → κ → κ → ℤ) (B E : ℝ) (hB : 1 ≤ B)
    (hE : 0 ≤ E) (hv : ∀ j < J, ∀ a b, ‖v j a b‖ ≤ B)
    (hJ : (3 * B) ^ (Fintype.card κ * Fintype.card κ) * E ≤ J) :
    ∃ (w : κ → κ → ℤ) (P : Finset ℕ), E ≤ P.card ∧ ∀ j ∈ P, j < J ∧ v j = w := by
  obtain ⟨w, -, hw⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to (s := Finset.range J) (f := v)
    (t := Fintype.piFinset fun _ : κ => Fintype.piFinset fun _ : κ => Finset.Icc (-(⌊B⌋₊ : ℤ)) ⌊B⌋₊) (b := E)
    (fun j hj => Fintype.mem_piFinset.2 fun a => Fintype.mem_piFinset.2 fun b => by
      have h := hv j (Finset.mem_range.1 hj) a b
      rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.le_floor, ← Int.natCast_floor_eq_floor (by linarith)] at h
      exact Finset.mem_Icc.2 (abs_le.1 h))
    ⟨0, Fintype.mem_piFinset.2 fun a => Fintype.mem_piFinset.2 fun b => by simp⟩ (by
      have h1 : (Finset.Icc (-(⌊B⌋₊ : ℤ)) ⌊B⌋₊).card = 2 * ⌊B⌋₊ + 1 := by
        rw [Int.card_Icc]
        omega
      have h2 := Nat.floor_le (zero_le_one.trans hB)
      rw [Finset.card_range, nsmul_eq_mul]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hE) hJ
      rw [Fintype.card_piFinset]
      simp only [Fintype.card_piFinset, h1, Finset.prod_const, Finset.card_univ]
      push_cast
      rw [← pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _)
  exact ⟨w, _, hw, fun j hj => ⟨Finset.mem_range.1 (Finset.mem_filter.1 hj).1, (Finset.mem_filter.1 hj).2⟩⟩

end SiegelZilberPink.SiegelHeightBound
