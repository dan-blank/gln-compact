import ForMathlib.Lie.CompactGroups.Structure.Proof.Bound
import ForMathlib.Lie.CompactGroups.Structure.Proof.Deformation
import ForMathlib.Lie.CompactGroups.Structure.Proof.Conjugacy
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

theorem isTorus_iff {T : Subgroup G} :
    IsTorus T ↔ IsClosed (T : Set G) ∧ IsConnected (T : Set G) ∧ IsMulCommutative T := by
  obtain ⟨n, σ, hσ, injσ, -⟩ := exists_orthogonal_representation ρ hρ inj
  have := T2Space.of_injective_continuous inj hρ
  exact ⟨IsTorus.isClosed_and, fun ⟨closed, connected, _⟩ => isTorus_of_isMulCommutative hσ injσ closed connected.2⟩

theorem IsTorus.exists_le_isMaximalTorus {S : Subgroup G} (hS : IsTorus S) : ∃ T, IsMaximalTorus T ∧ S ≤ T := by
  obtain ⟨n, σ, hσ, injσ, -⟩ := exists_orthogonal_representation ρ hρ inj
  have := T2Space.of_injective_continuous inj hρ
  obtain ⟨_, ⟨T, ⟨hT, le⟩, rfl⟩, max⟩ := set_has_maximal_iff_noetherian.2 inferInstance
    ((fun T => (lieAlgebra σ T).toSubmodule) '' {T | IsTorus T ∧ S ≤ T}) ⟨_, S, ⟨hS, le_rfl⟩, rfl⟩
  exact ⟨T, ⟨hT, fun U hU h => le_of_lieAlgebra_le hσ injσ hU.isClosed_and.1 hU.isClosed_and.2.1.2 hT.isClosed_and.1
    (eq_of_le_of_not_lt (a := (lieAlgebra σ T).toSubmodule) (lieAlgebra_mono h) (max _ ⟨U, ⟨hU, le.trans h⟩, rfl⟩)).ge⟩,
    le⟩

theorem IsMaximalTorus.exists_conj {T T' : Subgroup G} (hT : IsMaximalTorus T) (hT' : IsMaximalTorus T') :
    ∃ g : G, MulAut.conj g • T = T' := by
  obtain ⟨n, σ, hσ, injσ, orth⟩ := exists_orthogonal_representation ρ hρ inj
  obtain ⟨g, le⟩ := hT'.exists_map_conj_le hσ injσ orth hT.1
  refine ⟨g, le_antisymm le fun x hx => ⟨_, hT.2 (hT'.1.conj g⁻¹) (fun t ht => ⟨_, le ⟨t, ht, rfl⟩, ?_⟩) ⟨x, hx, rfl⟩, ?_⟩⟩
  all_goals simp [mul_assoc]

variable [ConnectedSpace G]

theorem IsTorus.exists_isMaximalTorus_of_mem_centralizer {S : Subgroup G} (hS : IsTorus S) {g : G}
    (hg : g ∈ Subgroup.centralizer (S : Set G)) : ∃ T, IsMaximalTorus T ∧ S ≤ T ∧ g ∈ T := by
  obtain ⟨n, σ, hσ, injσ, orth⟩ := exists_orthogonal_representation ρ hρ inj
  have := T2Space.of_injective_continuous inj hρ
  have closed : IsClosed (Subgroup.centralizer {g} : Set G) := Set.isClosed_centralizer _
  obtain ⟨X, hX, e⟩ := exists_exp_eq_of_mem hσ (H := ⊤) (by simp) isPreconnected_univ (Subgroup.mem_top g)
  obtain ⟨Y, hY, reg⟩ := hS.exists_commute_imp hσ orth
  obtain ⟨c, hc, comm⟩ := exists_commute_conj hσ orth closed
    (lieAlgebra_mono (fun s hs => Subgroup.mem_centralizer_singleton_iff.2 (hg s hs)) hY)
    ((mem_lieAlgebra hσ closed (X := X)).2 fun t => ((mem_lieAlgebra hσ (by simp)).1 hX t).imp fun u hu =>
      ⟨Subgroup.mem_centralizer_singleton_iff.2 (injσ (by
        rw [map_mul, map_mul, hu.2, ← e]
        exact ((Commute.refl X).smul_left t).exp.eq)), hu.2⟩)
  obtain ⟨T, hT, le, mem⟩ := hS.exists_le_of_commute hσ injσ
    (conj_mem_lieAlgebra hσ (g := c) (by simp) (by simp) (by simp) hX) (reg _ comm)
  obtain ⟨t, ht, e'⟩ := exists_map_eq_exp hσ hT.isClosed_and.1 mem
  rw [exp_map_conj, e, ← map_mul, ← map_mul, Subgroup.mem_centralizer_singleton_iff.1 hc, mul_inv_cancel_right] at e'
  obtain ⟨U, hU, le'⟩ := hT.exists_le_isMaximalTorus ρ hρ inj
  exact ⟨U, hU, le.trans le', le' (injσ e' ▸ ht)⟩

theorem exists_mem_isMaximalTorus (g : G) : ∃ T, IsMaximalTorus T ∧ g ∈ T :=
  have := T2Space.of_injective_continuous inj hρ
  (((isTorus_iff ρ hρ inj (T := ⊥)).2 ⟨isClosed_singleton, isConnected_singleton, inferInstance⟩
    ).exists_isMaximalTorus_of_mem_centralizer ρ hρ inj fun _ h => by simp [Subgroup.mem_bot.1 h]).imp
      fun _ h => ⟨h.1, h.2.2⟩

theorem IsMaximalTorus.exists_isConj {T : Subgroup G} (hT : IsMaximalTorus T) (g : G) : ∃ t ∈ T, IsConj g t := by
  obtain ⟨U, hU, mem⟩ := exists_mem_isMaximalTorus ρ hρ inj g
  obtain ⟨k, rfl⟩ := hU.exists_conj ρ hρ inj hT
  exact ⟨_, ⟨g, mem, rfl⟩, isConj_iff.2 ⟨k, rfl⟩⟩

end Abstract

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℝ)} (compact : IsCompact (G : Set (GL n ℝ)))
  {𝔤 : LieSubalgebra ℝ (Matrix n n ℝ)} (h𝔤 : ∀ X, X ∈ 𝔤 ↔ ∀ t : ℝ, expGL (t • X) ∈ G)

include compact h𝔤

end Science.CompactGroups
