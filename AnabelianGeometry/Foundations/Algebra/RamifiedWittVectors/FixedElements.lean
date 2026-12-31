import Mathlib
import AnabelianGeometry.Foundations.Algebra.RamifiedWittVectors.ClosedRange
import AnabelianGeometry.Foundations.Algebra.RamifiedWittVectors.Injectivity

namespace PadicSections.G.RamifiedWittVectors.WittFixedClosed

noncomputable section

open TensorProduct

variable (p : ℕ) [Fact p.Prime] (E : Polynomial ℤ) {k₀ k : Type} [CommRing k₀] [CommRing k]

variable [CharP k₀ p] [PerfectRing k₀ p] [CharP k p] [PerfectRing k p]

theorem closed (hE : Eis p E) (hW1 : W1) (f : k₀ →+* k) (x : RamifiedWittVector p E k)
    (h : ∀ n : ℕ, ∃ z, pw p E k ^ n ∣ x - wm p E f z) : x ∈ (wm p E f).range := by
  obtain ⟨u, hu⟩ := (hW1 p E k hE).2.2.2.2
  rw [WittMapRange.mem_range_iff p E hE.1]
  intro i
  apply WittRangeSaturated.closed f
  intro m
  obtain ⟨z, hz⟩ := h (E.natDegree * m)
  have hd : (p : RamifiedWittVector p E k) ^ m ∣ pw p E k ^ (E.natDegree * m) := by
    refine ⟨(↑u⁻¹ : RamifiedWittVector p E k) ^ m, ?_⟩
    rw [hu, pow_mul, mul_pow, mul_comm, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
  have := (WittTeichmullerReduction.dvd_iff p E k hE.1 _ m).1 (dvd_trans hd hz) i
  refine ⟨(WittTeichmullerReduction.bas p E k₀ hE.1).repr z i, ?_⟩
  rwa [map_sub, Finsupp.sub_apply, WittMapRange.repr_basis_ramifiedWittMap] at this

end

end PadicSections.G.RamifiedWittVectors.WittFixedClosed
