import ForMathlib.Lie.CompactGroups.Proof.Averaging
import ForMathlib.Lie.MatrixGroups.Theorems
import ForMathlib.Operators.QuantumControl.UnitaryGroups
import ForMathlib.Lie.CompactGroups.Proof.Exponential
import ForMathlib.Lie.CompactGroups.Proof.Roots

open NormedSpace
open scoped Matrix commutatorElement

namespace Science.CompactGroups

open QuantumControl

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "⟪" X ", " Y "⟫" => traceInner X Y

variable {n : Type*} [Fintype n] [DecidableEq n]

section
variable {G : Submonoid (Matrix n n ℝ)} (compact : IsCompact (G : Set (Matrix n n ℝ)))
  (connected : IsPreconnected (G : Set (Matrix n n ℝ))) (orth : G ≤ Matrix.orthogonalGroup n ℝ)

include compact connected orth

open scoped Matrix.Norms.Operator in
private theorem exists_lieSubalgebra_exp : ∃ 𝔤 : LieSubalgebra ℝ (Matrix n n ℝ), ↑𝔤 = lieAlgebraOf G ∧
    ∀ g ∈ G, ∃ T ∈ 𝔤, exp T = g := by
  have units (g) (h : g ∈ G) : IsUnit g := (Unitary.toUnits ⟨_, orth h⟩).isUnit
  obtain ⟨𝔤, h𝔤⟩ := exists_lieSubalgebra compact.isClosed fun g => inverse_mem compact units
  exact ⟨𝔤, h𝔤, fun g hg => exists_exp_eq_of_isCompact compact orth h𝔤
    ((reachable_eq_of_rank compact connected units h𝔤.le (h𝔤.ge.trans LieSubalgebra.subset_lieSpan)).ge hg)⟩

end

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  (ρ : G →* Matrix n n ℝ) (hρ : Continuous ρ)

include hρ

private theorem exists_orthogonal : ∃ (Q : GL n ℝ) (σ : G →* Matrix n n ℝ), (∀ g, ρ g = (Q⁻¹).val * σ g * Q.val) ∧
    IsCompact (MonoidHom.mrange σ : Set (Matrix n n ℝ)) ∧ IsPreconnected (MonoidHom.mrange σ : Set (Matrix n n ℝ)) ∧
      MonoidHom.mrange σ ≤ Matrix.orthogonalGroup n ℝ := by
  obtain ⟨Q, hQ⟩ := exists_conj_mem_orthogonalGroup ρ hρ
  have cont : Continuous fun g => Q.val * ρ g * (Q⁻¹).val := by fun_prop
  exact ⟨Q, ⟨⟨fun g => Q.val * ρ g * (Q⁻¹).val, by simp⟩, by simp [mul_assoc]⟩, by simp [mul_assoc],
    isCompact_range cont, isPreconnected_range cont, by rintro _ ⟨g, rfl⟩; exact hQ g⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G] hρ in
private theorem conj_mem_lieAlgebraOf_mrange {Q : GL n ℝ} {σ : G →* Matrix n n ℝ} (h : ∀ g, ρ g = (Q⁻¹).val * σ g * Q.val)
    {X : Matrix n n ℝ} (hX : X ∈ lieAlgebraOf (MonoidHom.mrange σ)) :
    (Q⁻¹).val * X * Q.val ∈ lieAlgebraOf (MonoidHom.mrange ρ) := fun t => by
  obtain ⟨g, hg⟩ := hX t
  exact ⟨g, by rw [h, hg, ← Matrix.exp_units_conj', mul_smul_comm, smul_mul_assoc]⟩

theorem exists_exp_eq_map (g : G) : ∃ X ∈ lieAlgebraOf (MonoidHom.mrange ρ), exp X = ρ g := by
  obtain ⟨Q, σ, h, compact, connected, orth⟩ := exists_orthogonal ρ hρ
  obtain ⟨𝔤, h𝔤, onto⟩ := exists_lieSubalgebra_exp compact connected orth
  obtain ⟨X, hX, e⟩ := onto _ ⟨g, rfl⟩
  exact ⟨_, conj_mem_lieAlgebraOf_mrange ρ h (h𝔤.le hX), by rw [h, ← e, Matrix.exp_units_conj']⟩

end Science.CompactGroups
