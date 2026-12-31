import GaussianModel.SteinbergForms.Automorphic.StandardLFunction.Tamagawa

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Close.Spectrum
open NumberField GaussianFoundations.Ideles Finset
open RamanujanBound.Lat hiding level diag
open RamanujanBound.Cusp (LatAt)
open SteinbergForms.Analysis.Standard (moebius sum_heckeValue)
open scoped Classical

open PowerSeries in
theorem prod_mul_geometric (s : Multiset ℂ) (r : ℂ) :
    ((s.map fun a => 1 - Polynomial.C (r * a) * .X).prod : Polynomial ℂ) * rescale r (s.map fun a => PowerSeries.mk (a ^ ·)).prod = 1 := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.coe_mul, (rescale r).map_mul]
    rw [mul_mul_mul_comm, ih, mul_one, mul_comm]
    simpa [rescale_mk, mul_pow] using congrArg (rescale (r * a)) (mk_one_mul_one_sub_eq_one ℂ)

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

theorem smul_mem_sublattices_iff (g : GL (Fin n) (v.adicCompletion E)) : g • A ∈ subs m (g • B) ↔ A ∈ subs m B := by
  rw [mem_sublattices, mem_sublattices, RamanujanBound.Lat.smul_le_smul, level_smul g A, level_smul g B, add_sub_assoc, add_right_inj]

end FormsAsCovers.Close.Spectrum
