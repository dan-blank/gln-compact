import GaussianModel.FormsAsCovers.Boundary.UnitHalves.Main
import GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.MassComparison
import GaussianModel.FormsAsCovers.SheafTests.Tubes.LatticeParameters
import GaussianModel.AllRanks.TestFunctions.Cutoff

namespace FormsAsCovers.Boundary.Good
open Grand Grand.Limit Grand.𝔸 Set Filter MeasureTheory
open scoped Matrix
variable {n : ℕ} {P : Type} [Divisors P] {c : P → Chain n} {h : GL (Fin n) 𝔸} {w : ℝ}

theorem exists_narrow (U : HasUnits c) (hw : 0 < w) : ∃ r > 0, ∀ (D : ℕ) [NeZero D] (φ : Test (Fin n) ℝ),
    (∀ x, φ x ≠ 0 → x ∈ Chain.box (r / D) (D : ℚ)⁻¹) → Tiny c fun p => half (c p) w φ - φ 0 * cutTime (c p) w := by
  let _ : HasField n := ⟨ℚ, n, (Half.dim_ne_zero c).bot_lt, by simp⟩
  refine tiny_half_narrow U (fun p => inv_surjective.forall.2 fun a φ => ?_) hw
  obtain ⟨k, ne, e⟩ : ∃ k : ℚ, k ≠ 0 ∧ a.1 = k.cast := ⟨a.1, a.ne_zero, rfl⟩
  have := (c p).G_shrink ne φ.val
  rw [← Chain.scalarGL_smul ne, ← Chain.multGL_eq_scalarGL ne e] at this
  simpa using this

end FormsAsCovers.Boundary.Good
