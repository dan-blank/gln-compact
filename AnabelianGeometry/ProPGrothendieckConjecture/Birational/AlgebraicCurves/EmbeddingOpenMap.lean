import AnabelianGeometry.ProPGrothendieckConjecture.Birational.FieldTowers
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.TowerDefs
import AnabelianGeometry.ProPGrothendieckConjecture.Birational.SubnormalStatements
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.NumberFieldCase

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField Filter Topology
section
variable {K E : Type} [Field K] [Field E] [Algebra K E]
theorem w0_fix {A : Set E} (σ : E ≃ₐ[K] E) (h : ∀ a ∈ A, σ a = a) : ∀ x ∈ adjoin K A, σ x = x := fun x m => by
  induction m using adjoin_induction with
  | mem x m => exact h x m
  | algebraMap c => exact σ.commutes c
  | add x y _ _ a b => rw [map_add, a, b]
  | inv x _ a => rw [map_inv₀, a]
  | mul x y _ _ a b => rw [map_mul, a, b]
theorem mem_nhds_one_iff_exists_finite_fixing [Algebra.IsAlgebraic K E] {V : Set (E ≃ₐ[K] E)} : V ∈ 𝓝 1 ↔ ∃ S : Set E, S.Finite ∧ ∀ g : E ≃ₐ[K] E, (∀ x ∈ S, g x = x) → g ∈ V := by
  refine ⟨fun h => ?_, fun ⟨S, f, h⟩ => mem_of_superset ((eventually_all_finite f).2 fun x _ => (stabilizer_isOpen_of_isIntegral x).mem_nhds (one_mem _)) h⟩
  obtain ⟨M, _, h⟩ := (krullTopology_mem_nhds_one_iff K E V).1 h
  obtain ⟨S, e⟩ := M.fg_of_fg_toSubalgebra (Subalgebra.fg_of_fg_toSubmodule (Module.Finite.iff_fg.1 ‹_›))
  exact ⟨S, S.finite_toSet, fun g o => h ((mem_fixingSubgroup_iff M g).2 (e ▸ w0_fix g o))⟩
end
end ProPGrothendieck.Birational₂
