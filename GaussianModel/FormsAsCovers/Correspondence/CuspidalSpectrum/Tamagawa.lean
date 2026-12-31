import GaussianModel.SteinbergForms.Automorphic.StandardLFunction.Tamagawa

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Close.Spectrum
open NumberField GaussianFoundations.Ideles Finset
open RamanujanBound.Lat hiding level diag
open RamanujanBound.Cusp (LatAt)
open SteinbergForms.Analysis.Standard (moebius sum_heckeValue)
open scoped Classical

variable {E : Type} [Field E] [NumberField E] {n m : ℕ} {v : Place E} {A B : LatAt n v}

noncomputable def subs (m : ℕ) (B : LatAt n v) : Finset (LatAt n v) := between (B.scale m) B (B.level - m)

theorem mem_sublattices : A ∈ subs m B ↔ A ≤ B ∧ A.level = B.level - m := by
  refine mem_between.trans (and_iff_right_of_imp fun ⟨l, e⟩ => ?_)
  obtain ⟨g, μ, rfl, rfl⟩ := exists_adapted B A
  rw [level_smul, level_diag] at e
  rw [RamanujanBound.Lat.smul_le_smul, ← RamanujanBound.Lat.diag_zero, diag_le_diag] at l
  rw [← smul_scale, RamanujanBound.Lat.smul_le_smul, ← RamanujanBound.Lat.diag_zero, scale_diag, diag_le_diag]
  intro i
  have := single_le_sum (f := μ) (fun i _ => l i) (mem_univ i)
  simp; omega

theorem mem_sublattices_zero : A ∈ subs 0 B ↔ A = B := by
  rw [mem_sublattices]
  exact ⟨fun h => eq_of_level_le h.1 (by simp [h.2]), by simp +contextual⟩

end FormsAsCovers.Close.Spectrum
