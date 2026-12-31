import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part13
import AnabelianGeometry.Foundations.AbelianVarieties.MinimalSubspace.SpanIntersection
import AnabelianGeometry.Foundations.AbelianVarieties.MinimalSubspace.AlgebraicValuesStatement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace RegularComponents

variable {K Ω X : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem decomp (L0 L : IntermediateField K Ω) (hle : L0 ≤ L) (A : Submodule L0 (X → Ω)) (Ψ : X → Ω)
    (h₁ : Ψ ∈ Submodule.span L (A : Set (X → Ω))) :
    ∃ (r : ℕ) (b : Fin r → Ω) (ψ : Fin r → X → Ω), (∀ l, b l ∈ L) ∧ LinearIndependent L0 b ∧
      (∀ l, ψ l ∈ A) ∧ Ψ = fun x => ∑ l, b l * ψ l x := by
  obtain ⟨n, c, g, hcg⟩ := Submodule.mem_span_set'.1 h₁
  let W : Submodule L0 Ω := Submodule.span L0 (Set.range (fun i => (c i : Ω)))
  have : FiniteDimensional L0 W := FiniteDimensional.span_of_finite L0 (Set.finite_range _)
  have : Module.Free L0 W := Module.Free.of_divisionRing L0 W
  let b := Module.finBasis L0 W
  have hπ : ∀ l, ∃ π : Ω →ₗ[L0] L0, π.comp W.subtype = b.coord l := fun l =>
    LinearMap.exists_extend (b.coord l)
  choose π hπe using hπ
  have hcW : ∀ i, (c i : Ω) ∈ W := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hπW : ∀ l (w : W), (π l (w : Ω)) = b.coord l w := fun l w => by
    rw [← hπe l]; rfl
  have hWL : ∀ w ∈ W, w ∈ L := fun w hw =>
    SpanFieldIntersection.span_le_field L0 L hle _ (by rintro _ ⟨i, rfl⟩; exact (c i).2) w hw
  have hrep : ∀ i, (c i : Ω) = ∑ l, (π l (c i) : Ω) * (b l : Ω) := by
    intro i
    have e := congrArg Subtype.val (b.sum_repr ⟨c i, hcW i⟩)
    rw [Submodule.coe_sum] at e
    simp only [Submodule.coe_smul] at e
    have hv : ∀ l, π l (c i) = b.repr ⟨c i, hcW i⟩ l := fun l => by
      have := hπW l ⟨c i, hcW i⟩
      rw [Module.Basis.coord_apply] at this
      exact this
    calc (c i : Ω) = ∑ l, (b.repr ⟨c i, hcW i⟩ l) • (b l : Ω) := e.symm
      _ = ∑ l, (π l (c i) : Ω) * (b l : Ω) := Finset.sum_congr rfl fun l _ => by rw [hv l]; rfl
  refine ⟨Module.finrank L0 W, fun l => (b l : Ω), fun l => ∑ i, π l (c i) • (g i : X → Ω),
    fun l => hWL _ (b l).2, b.linearIndependent.map' W.subtype (Submodule.ker_subtype W),
    fun l => A.sum_mem fun i _ => A.smul_mem _ (g i).2, ?_⟩
  funext x
  rw [← hcg]
  simp only [Finset.sum_apply, SpanFieldIntersection.smul_fun_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hr := hrep i
  calc _ = (∑ l, (π l (c i) : Ω) * (b l : Ω)) * (g i : X → Ω) x := by rw [← hr]
    _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by ring

end RegularComponents

end PadicSections.G.Mv
