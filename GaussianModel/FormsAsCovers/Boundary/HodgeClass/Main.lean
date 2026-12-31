import GaussianModel.FormsAsCovers.Boundary.HodgeClass.SliceImage
import GaussianModel.FormsAsCovers.SheafTests.Complexes.CutPolynomialGrowth

noncomputable section
namespace FormsAsCovers.Boundary.Hodge
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large RamanujanBound.Lines Grand.GradedComplexes FormsAsCovers.Bound.Layers FormsAsCovers.Tests FormsAsCovers.Tests.Mods Finset
open RamanujanBound.Descent (toCone tri_cone)
open scoped ENNReal

theorem sum_quarter (f : ℤ → ℝ≥0∞) (s : Finset ℤ) (c : ℤ) : ∑ k ∈ s, f (k / 4 + c) ≤ 4 * ∑' j, f j := by
  refine (ENNReal.sum_le_tsum s).trans (((Int.divModEquiv 4).tsum_eq fun p => f (p.1 + c)).trans ?_).le
  simpa [ENNReal.tsum_prod', ENNReal.tsum_mul_left] using congrArg (4 * ·) ((Equiv.addRight c).tsum_eq f)

section
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {d y : Form 𝒜}

theorem hrank_le_of_dvd (h : d ∣ y) (E : 𝔸.Large R) (a j) : hrank (E.times y.cen y.g) a j ≤ E.hl (a + d.g) j := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨e, h⟩ := exists_times_mul d z E
  rw [h]; exact (hrank_comp_le_left ..).trans ((hrank_comp_le_left ..).trans ((hrank_le_tgt ..).trans_eq (by simp)))

abbrev mulBy (y : Form 𝒜) (M : 𝔸.Mod R) : M ⟶ (tw y.g).obj M := ObjectProperty.homMk (M.obj.times y.cen y.g)

end

end FormsAsCovers.Boundary.Hodge
