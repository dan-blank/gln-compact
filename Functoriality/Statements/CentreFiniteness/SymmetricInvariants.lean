import Functoriality.Statements.CentreFiniteness.Defs
section
open NumberField Matrix MvPolynomial
open scoped ContDiff Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.Z.E
open AutomorphicRepresentation AutomorphicRepComparison.Z
section ge
variable {B : Type} [Ring B] [Algebra ℂ B] {T : Type} [Fintype T] {n : ℕ} {A : Type} [CommRing A] [Algebra ℝ A]
  {χ : T → A →ₐ[ℝ] ℂ} {E : T → Fin n → Fin n → B} {L : Matrix (Fin n) (Fin n) A → B}

theorem dual (hs : Split χ) (τ : T) : ∃ (m : ℕ) (c : Fin m → ℂ) (x : Fin m → A),
    ∀ τ', ∑ k, c k * χ τ' (x k) = if τ' = τ then 1 else 0 := by
  have h : (Pi.single τ 1 : T → ℂ) ∈ Submodule.span ℂ (Set.range fun (x : A) (τ : T) => χ τ x) := by
    rw [hs.1]; trivial
  obtain ⟨m, c, g, e⟩ := Submodule.mem_span_set'.1 h
  choose x hx using fun k => (g k).2
  refine ⟨m, c, x, fun τ' => ?_⟩
  have := congrFun e τ'
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hx] at this
  rw [this, Pi.single_apply]

end ge
end AutomorphicRepComparison.Z.E
end
end
