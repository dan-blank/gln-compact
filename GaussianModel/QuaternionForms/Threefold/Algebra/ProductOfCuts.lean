import GaussianModel.QuaternionForms.Threefold.Algebra.Products

noncomputable section
namespace QuaternionForms.Walls.Circles
open Finset Function Filter Topology MeasureTheory Variety

variable {B J : Type} [NRing B] [DecidableEq J] {y : Pt B} [y.IsAnchored]

instance (V : Var y) : Nonempty V.X :=
  have : IsProbabilityMeasure (V.Z.gauss y 1) := ⟨gauss_univ (by simp)⟩
  let ⟨x, m⟩ := (show ∀ᵐ x ∂V.Z.gauss y 1, x ∈ V.Z.space y from ae_mem_space).exists
  ⟨x, m⟩

variable (y J) in
structure Family : Type 1 where
  V : J → Var y
  c (j) : Multiset (Form (V j).X)
  φ (j) : (V j).X → ℝ
  testsFamily (j) : Tests (V j).H (φ j) (c j)

abbrev Family.Smooth (F : Family J y) (j) (f : (F.V j).X → ℝ) : Prop := SmoothOn (F.V j).H f (tsupport (F.φ j))

structure Part (F : Family J y) (s : Finset J) (P : Var y) (p : ∀ j, P.X → (F.V j).X) (Φ : P.X → ℝ) (C : Multiset (Form P.X)) : Prop where
  dim : P.dim = ∑ j ∈ s, (F.V j).dim
  maps : ∃ π : ∀ j ∈ s, Map (F.V j) P, (∀ j m, p j = π j m) ∧ ∀ j m k n, j ≠ k → (π j m).hom.Indep (π k n).hom
  test : Φ = ∏ j ∈ s, F.φ j ∘ p j
  forms : C = ∑ j ∈ s, (F.c j).map (.comap (p j))
  testsPart : Tests P.H Φ C

variable {F : Family J y} {s s' : Finset J} {P P' Q : Var y}

variable (F) in
theorem Part.single (j) : ∃ p, Part F {j} (F.V j) p (F.φ j) (F.c j) ∧ p j = id := by
  obtain ⟨p, e⟩ : ∃ p : ∀ k, (F.V j).X → (F.V k).X, p j = id := ⟨update (fun _ _ => Classical.arbitrary _) j id, update_self ..⟩
  refine ⟨p, ⟨by simp, ⟨fun k m => mem_singleton.1 m ▸ ⟨.id _, rfl, rfl⟩, fun k m => ?_,
    fun _ a _ b n => (n ((mem_singleton.1 a).trans (mem_singleton.1 b).symm)).elim⟩, by simp [e], ?_, F.testsFamily j⟩, e⟩
  · obtain rfl := mem_singleton.1 m
    exact e
  · rw [sum_singleton, e]
    exact (Multiset.map_id' _).symm.trans (Multiset.map_congr rfl (by rintro (_ | _) _ <;> rfl))

variable [Fintype J]

end QuaternionForms.Walls.Circles
