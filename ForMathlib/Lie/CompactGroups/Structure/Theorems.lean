import ForMathlib.Lie.CompactGroups.Proof.Basic
import ForMathlib.Lie.MatrixGroups.Theorems
import ForMathlib.Operators.QuantumControl.UnitaryGroups
import ForMathlib.Lie.CompactGroups.Structure.Proof.LieAlgebra
import ForMathlib.Lie.MatrixGroups.Defs

open NormedSpace Filter Topology
open scoped Pointwise commutatorElement

namespace Science.CompactGroups

open CharacterRegularity (expGL)
open QuantumControl

attribute [local instance 100] LieRing.ofAssociativeRing

section Abstract

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul ℝ A]
  [T2Space A] (ρ : G →* A) (hρ : Continuous ρ) (inj : Function.Injective ρ)

include hρ inj

theorem isOpen_connectedComponentOfOne : IsOpen (Subgroup.connectedComponentOfOne G : Set G) := by
  obtain ⟨n, σ, hσ, injσ, -⟩ := exists_orthogonal_representation ρ hρ inj
  refine (isOpen_subgroupOf hσ injσ (H := ⊤) (S := .connectedComponentOfOne G) (by simp) isClosed_connectedComponent
    fun X hX => (mem_lieAlgebra hσ isClosed_connectedComponent).2 fun t => ?_).preimage
      (continuous_id.subtype_mk fun _ => trivial)
  obtain ⟨g, -, e⟩ := (mem_lieAlgebra hσ (by simp)).1 hX t
  exact ⟨g, (connectedComponentIn_univ 1).le (mem_connectedComponentIn hσ injσ (H := ⊤) (by simp)
    ((lieAlgebra σ ⊤).smul_mem t hX) e), e⟩

variable [ConnectedSpace G]

end Abstract

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℝ)} (compact : IsCompact (G : Set (GL n ℝ)))
  {𝔤 : LieSubalgebra ℝ (Matrix n n ℝ)} (h𝔤 : ∀ X, X ∈ 𝔤 ↔ ∀ t : ℝ, expGL (t • X) ∈ G)

include compact h𝔤

end Science.CompactGroups
