import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part09
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.WeightOneOccurs

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.X
open Module Multiplicative Function
open ProPGrothendieck.MeasureValuedCocycles (Pf)
theorem hasEigenvalue_inv_of_scaled_form {k V : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] (A : End k V) (ω : V →ₗ[k] V →ₗ[k] k) (u α : k)
    (h : ∀ l m, u * ω (A l) (A m) = ω l m) (nd : ∀ l, l ≠ 0 → ∃ m, ω l m ≠ 0) (ha : A.HasEigenvalue α) : u * α ≠ 0 ∧ A.HasEigenvalue (u * α)⁻¹ := by
  obtain ⟨l, hl⟩ := ha.exists_hasEigenvector
  obtain ⟨m₀, hm₀⟩ := nd l hl.2
  have e : ∀ m, ω l m = u * α * ω l (A m) := fun m => by rw [← h, hl.apply_eq_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_assoc]
  have n0 : u * α ≠ 0 := fun z => hm₀ (by rw [e, z, zero_mul])
  refine ⟨n0, by_contra fun c => hm₀ ?_⟩
  rw [End.hasEigenvalue_iff_mem_spectrum, spectrum.mem_iff, not_not, End.isUnit_iff] at c
  obtain ⟨m, rfl⟩ := c.2 m₀
  rw [LinearMap.sub_apply, map_sub, Module.algebraMap_end_apply, map_smul, smul_eq_mul, e m, ← mul_assoc, inv_mul_cancel₀ n0, one_mul, sub_self]
variable {p : ℕ} [Fact p.Prime] {h k : ℕ} {Q : Type} [Group Q] [TopologicalSpace Q] [Pf Q]
end ProPGrothendieck.MotivicMarkedExtensions.X
