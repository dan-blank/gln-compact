import Mathlib

noncomputable section
namespace GaussianFoundations.Motives.Arms
open Filter Topology Set
open scoped RealInnerProductSpace
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ν : AddGroupSeminorm E}

theorem exists_hilbert {G : Type} {K : G → G → ℝ} (symm : ∀ z z', K z z' = K z' z) (pos : ∀ (s : Finset G) (c : G → ℝ), 0 ≤ ∑ z ∈ s, ∑ z' ∈ s, c z * c z' * K z z') :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H) (v : G → H), ∀ z z', ⟪v z, v z'⟫ = K z z' := by
  let Q : (G →₀ ℝ) →ₗ[ℝ] (G →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ fun z => Finsupp.linearCombination ℝ (K z)
  have e (a b) : Q a b = ∑ z ∈ a.support, ∑ z' ∈ b.support, a z * b z' * K z z' := by
    simp [Q, Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum, mul_assoc]
  let core : PreInnerProductSpace.Core ℝ (G →₀ ℝ) :=
    { inner a b := Q a b
      conj_inner_symm a b := by rw [e, e, Finset.sum_comm]; simp [symm, mul_comm]
      re_inner_nonneg a := by rw [e]; exact pos ..
      add_left := by simp
      smul_left := by simp }
  let _ := InnerProductSpace.Core.toSeminormedAddCommGroup (c := core)
  let _ := InnerProductSpace.ofCore core
  exact ⟨UniformSpace.Completion (G →₀ ℝ), inferInstance, inferInstance, inferInstance, fun z => (Finsupp.single z 1 : G →₀ ℝ), fun z z' =>
    (UniformSpace.Completion.inner_coe ..).trans (show Q _ _ = _ by simp [Q])⟩

end GaussianFoundations.Motives.Arms
