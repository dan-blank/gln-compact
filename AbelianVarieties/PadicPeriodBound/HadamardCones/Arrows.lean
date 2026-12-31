import AbelianVarieties.PadicPeriodBound.HadamardCones.FreeMeans

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace HadamardCones
open AbcFoundations HCone Hadamard HeightLimitLattices
universe u v w
variable {X : Type u} {Y : Type v} [MetricSpace X] [Hadamard X] [HCone X] [MetricSpace Y] [Hadamard Y] [HCone Y]

variable {K K' A A' B B' : Set X} {x x' y y' z w c κ F : X} {σ τ ρ : X → X} {r : X → Y} {E : IsometryFamily X}

namespace Arr
theorem inner_eq_norm_sq (h : Arr σ x y) : ip (x ⊞₂ y) (σ x) = nrm x ^ 2 := by
  have := h.iso.cone_inner_map_map (x ⊞₂ y) x
  rwa [h.sum, coneInner_comm _ x, inner_box_self₄, h.perp, add_zero] at this
theorem eq (h : Arr σ x y) : σ x ⊞₂ y = x ⊞₂ y := by
  have := h.sum
  rwa [h.iso.box, h.fix] at this
theorem of_eq (i : Iso σ) (p : ip x y = 0) (f : σ y = y) (h : σ x ⊞₂ y = x ⊞₂ y) : Arr σ x y := ⟨i, p, f, by rw [i.box, f, h]⟩
theorem congr (h : Arr σ x y) (i : Iso τ) (e : τ x = σ x) (f : τ y = y) : Arr τ x y := of_eq i h.perp f (e ▸ h.eq)
theorem add (h : Arr σ x y) (k : Arr σ x' y') (p : Perp {x, x'} {y, y'}) : Arr σ (x ⊞₂ x') (y ⊞₂ y') := ⟨h.iso,
  p _ ((cone_convexHull _).box (sub_co _ (by simp)) (sub_co _ (by simp))) _ ((cone_convexHull _).box (sub_co _ (by simp)) (sub_co _ (by simp))),
  by rw [h.iso.box, h.fix, k.fix], by rw [← p.four.2, h.iso.box, h.sum, k.sum]⟩
theorem arrow_mean_right_of_perp_orbit (h : ∀ z ∈ E.orb y, Arr σ x z) (p : Perp {x} (E.orb y)) : Arr σ x (E.av y) := have i := (h y IsometryFamily.Orb.refl).iso
  ⟨i, p _ (sub_co _ rfl) _ (E.average_mem_hull_orbit y), IsometryFamily.average_mem_of_closedConvex (K := {z | σ z = z}) (cc_eq i Iso.id) fun z a => (h z a).fix,
    (IsometryFamily.average_mem_of_closedConvex (p.cc (cc_eq i Iso.id)) fun z a => ⟨sub_co _ a, (h z a).sum⟩).2⟩
theorem arrow_mean_left_of_perp_orbit (h : ∀ z ∈ E.orb x, Arr σ z y) (p : Perp (E.orb x) {y}) : Arr σ (E.av x) y := by
  refine ⟨(h x IsometryFamily.Orb.refl).iso, p _ (E.average_mem_hull_orbit x) _ (sub_co _ rfl), (h x IsometryFamily.Orb.refl).fix, ?_⟩
  rw [box_comm]
  exact (IsometryFamily.average_mem_of_closedConvex (p.symm.cc (cc_eq (h x IsometryFamily.Orb.refl).iso Iso.id)) fun z a => ⟨sub_co _ a, by rw [box_comm]; exact (h z a).sum⟩).2
theorem move (h : Arr σ x y) (i : Iso τ) (k : ∀ z, σ (τ z) = τ (σ z)) : Arr σ (τ x) (τ y) :=
  ⟨h.iso, by rw [i.cone_inner_map_map, h.perp], by rw [k, h.fix], by rw [← i.box, k, h.sum]⟩
theorem average_right (h : Arr σ x y) (k : E.Comm σ) (f : x ∈ E.Fix) (p : Perp {x} (E.orb y)) : Arr σ x (E.av y) := arrow_mean_right_of_perp_orbit (IsometryFamily.orb_le (A := {z | Arr σ x z}) h fun τ a _ b => by simpa only [f τ a, mem_setOf_eq] using b.move (E.iso τ a) (k τ a)) p
theorem average_left (h : Arr σ x y) (k : E.Comm σ) (f : y ∈ E.Fix) (p : Perp (E.orb x) {y}) : Arr σ (E.av x) y := arrow_mean_left_of_perp_orbit (IsometryFamily.orb_le (A := {z | Arr σ z y}) h fun τ a _ b => by simpa only [f τ a, mem_setOf_eq] using b.move (E.iso τ a) (k τ a)) p
theorem O (h : Arr σ x' y) (e : x' ⊞₂ σ x' = x' ⊞₂ x) (p : Perp {x'} {x, y}) : nrm x' ^ 2 ≤ ip x y := by
  have a := coneInner_box_superadditive (x' ⊞₂ y) x' (σ x')
  rw [e, h.inner_eq_norm_sq, (p.mono (A' := {x', x'}) (B' := {y, x}) (by simp) (pair_comm _ _).le).four.1, coneInner_comm, inner_box_self₄, h.perp, coneInner_self] at a
  linarith [coneInner_comm x y]
end Arr
end HadamardCones
