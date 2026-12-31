import AbelianVarieties.PadicPeriodBound.HadamardCones.ReadingsAlongFilter
import AbcConjecture.Foundations.JetTheory.Projections

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace HadamardCones
open AbcFoundations HCone Hadamard HeightLimitLattices
universe u v w
variable {X : Type u} {Y : Type v} [MetricSpace X] [Hadamard X] [HCone X] [MetricSpace Y] [Hadamard Y] [HCone Y]

variable {K K' A A' B B' : Set X} {x x' y y' z w c κ F : X} {σ τ ρ : X → X} {r : X → Y} {E : IsometryFamily X}

theorem cc_near (h : IsClosedConvex K) (ne : K.Nonempty) (a : ℝ) : IsClosedConvex {x | ∃ u ∈ K, dist u x ≤ a} := by
  have k : IsClosedConvexNonempty K := ⟨h.1, h.2, ne⟩
  refine ⟨?_, fun x ⟨u, m, e⟩ y ⟨u', m', e'⟩ t ht => ⟨_, h.2 u m u' m' t ht, (cc₂_dist Iso.id a).2 (u, x) e (u', y) e' t ht⟩⟩
  convert isClosed_le (f := fun x => dist x (proj K x)) (continuous_id.dist (proj_lip k).continuous) (continuous_const (y := a)) using 3 with x
  exact ⟨fun ⟨u, m, e⟩ => (dist_proj_le k x m).trans ((dist_comm _ _).trans_le e), fun e => ⟨_, proj_mem k x, (dist_comm _ _).trans_le e⟩⟩
theorem cc_pre_iso {C : Set Y} (i : Iso r) (h : IsClosedConvex C) : IsClosedConvex {x | r x ∈ C} :=
  ⟨h.1.preimage i.1.continuous, fun x a y b t ht => by rw [mem_setOf_eq, isometry_geo i.1 _ _ ht]; exact h.2 _ a _ b t ht⟩
end HadamardCones
