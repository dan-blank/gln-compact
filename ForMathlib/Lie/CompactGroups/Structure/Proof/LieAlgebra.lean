import ForMathlib.Calculus.MatrixExpContinuous
import ForMathlib.Lie.CompactGroups.Proof.Averaging
import ForMathlib.Lie.CompactGroups.Proof.Basic
import ForMathlib.Lie.MatrixGroups.Theorems
import ForMathlib.Operators.QuantumControl.UnitaryGroups
import ForMathlib.Lie.CompactGroups.Proof.Exponential
import ForMathlib.Lie.CompactGroups.Structure.Proof.Defs

open NormedSpace Filter Topology
open scoped Matrix

namespace Science.CompactGroups

open QuantumControl

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G n : Type*} [Group G] [Fintype n] [DecidableEq n] {σ : G →* Matrix n n ℝ} {H S : Subgroup G}
  {X B : Matrix n n ℝ}

theorem exists_orthogonal_representation {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [ContinuousSMul ℝ A] [T2Space A] (ρ : G →* A) (hρ : Continuous ρ) (inj : Function.Injective ρ) :
    ∃ (n : ℕ) (σ : G →* Matrix (Fin n) (Fin n) ℝ), Continuous σ ∧ Function.Injective σ ∧
      ∀ g, σ g ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  let L := Algebra.leftMulMatrix (Module.finBasis ℝ A)
  have cont : Continuous fun g => L (ρ g) := L.toLinearMap.continuous_of_finiteDimensional.comp hρ
  obtain ⟨Q, hQ⟩ := exists_conj_mem_orthogonalGroup (L.toRingHom.toMonoidHom.comp ρ) cont
  exact ⟨_, ⟨⟨fun g => Q.val * L (ρ g) * (Q⁻¹).val, by simp⟩, by simp [mul_assoc]⟩,
    (continuous_const.mul cont).mul continuous_const, fun _ _ h => inj (Algebra.leftMulMatrix_injective
      (Module.finBasis ℝ A) (Q.mul_right_inj.1 ((Q⁻¹).mul_left_inj.1 h))), hQ⟩

variable [TopologicalSpace G] [CompactSpace G] (hσ : Continuous σ)

include hσ

open scoped Matrix.Norms.Operator in
private theorem inverse_mem_map (closed : IsClosed (H : Set G)) :
    ∀ g ∈ H.toSubmonoid.map σ, Ring.inverse g ∈ H.toSubmonoid.map σ := fun _ =>
  inverse_mem (closed.isCompact.image hσ) (by rintro _ ⟨g, -, rfl⟩; exact (Group.isUnit g).map σ)

open scoped Matrix.Norms.Operator in
theorem mem_lieAlgebra (closed : IsClosed (H : Set G)) :
    X ∈ lieAlgebra σ H ↔ ∀ t : ℝ, ∃ g ∈ H, σ g = exp (t • X) := by
  obtain ⟨𝔤, h⟩ := exists_lieSubalgebra (G := H.toSubmonoid.map σ) (closed.isCompact.image hσ).isClosed
    (inverse_mem_map hσ closed)
  exact (congrArg (X ∈ ·) ((congrArg (LieSubalgebra.lieSpan ℝ _) h.symm).trans (LieSubalgebra.lieSpan_eq 𝔤))).to_iff.trans
    (Set.ext_iff.1 h X)

theorem exists_map_eq_exp (closed : IsClosed (H : Set G)) (hX : X ∈ lieAlgebra σ H) : ∃ g ∈ H, σ g = exp X := by
  simpa using (mem_lieAlgebra hσ closed).1 hX 1

variable [IsTopologicalGroup G]

variable (inj : Function.Injective σ)

include inj

omit [IsTopologicalGroup G] in
theorem mem_connectedComponentIn (closed : IsClosed (H : Set G)) (hX : X ∈ lieAlgebra σ H) {g : G} (e : σ g = exp X) :
    g ∈ connectedComponentIn (H : Set G) 1 := by
  choose u hu e' using (mem_lieAlgebra hσ closed).1 hX
  refine (isPreconnected_range (f := u) ((hσ.isClosedEmbedding inj).isInducing.continuous_iff.2 ?_)
    ).subset_connectedComponentIn ⟨0, inj (by simp [e'])⟩ (Set.range_subset_iff.2 hu) ⟨1, inj (by simp [e', e])⟩
  rw [show σ ∘ u = fun t : ℝ => exp (t • X) from funext e']
  exact continuous_exp_matrix.comp (by fun_prop)

open scoped Matrix.Norms.Operator in
theorem isOpen_subgroupOf (hH : IsClosed (H : Set G)) (hS : IsClosed (S : Set G))
    (h : lieAlgebra σ H ≤ lieAlgebra σ S) : IsOpen (S.subgroupOf H : Set H) := by
  have near := eventually_exists_exp_eq (G := H.toSubmonoid.map σ) (hH.isCompact.image hσ).isClosed
    (inverse_mem_map hσ hH) univ_mem
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1)
    ((((hσ.comp continuous_subtype_val).tendsto' 1 1 (by simp)).eventually near).mono fun g hg => ?_)
  obtain ⟨X, hX, -, e⟩ := hg ⟨g, g.2, rfl⟩
  obtain ⟨x, hx, e'⟩ := exists_map_eq_exp hσ hS (h (LieSubalgebra.subset_lieSpan hX))
  exact show g.1 ∈ S from inj (e'.trans e) ▸ hx

end Science.CompactGroups
