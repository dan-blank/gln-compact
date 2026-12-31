import AbelianVarieties.PadicPeriodBound.HadamardCones.Means

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace HadamardCones
open AbcFoundations HCone Hadamard HeightLimitLattices
universe u v w
variable {X : Type u} {Y : Type v} [MetricSpace X] [Hadamard X] [HCone X] [MetricSpace Y] [Hadamard Y] [HCone Y]

variable {K K' A A' B B' : Set X} {x x' y y' z w c κ F : X} {σ τ ρ : X → X} {r : X → Y} {E : IsometryFamily X}

namespace IsometryFamily
theorem free_iff : E.Free x ↔ E.av x = 0 := ⟨fun h => mean_eq_of_inner_fixed_le E.cone_fixedSet.zero (by simp) (by simpa [Free] using h), fun h m c => by simpa [h] using inner_le_inner_average c x⟩
theorem Free.mono {E' : IsometryFamily X} (h : E.Free x) (l : E'.Fix ⊆ E.Fix) : E'.Free x := fun m c => h m (l c)
theorem free_of_flat {s : ℕ → X} (o : ∀ i, s i ∈ E.orb x) (f : Flat (range s)) (p : ∀ i k, i ≠ k → ip (s i) (s k) ≤ 0) : E.Free x := by
  refine free_iff.2 (nrm_eq_zero.1 (le_antisymm (norm_average_le₂ (C := nrm x ^ 2) le_rfl o fun n => ?_) (nrm_nonneg _)))
  rw [f.nrm_sum fun i _ => sub_co _ ⟨i, rfl⟩]
  refine (Finset.sum_le_card_nsmul _ _ (nrm x ^ 2) fun i a => ?_).trans (by simp [mul_comm])
  rw [← Finset.add_sum_erase _ _ a, coneInner_self, (norm_eq_and_inner_fixed_eq_of_mem_orbit (o i)).1]
  exact add_le_of_nonpos_right (Finset.sum_nonpos fun k b => p _ _ (Finset.ne_of_mem_erase b).symm)
theorem Free.perp (h : E.Free x) (f : B ⊆ E.Fix) (p : ∀ y ∈ B, 0 ≤ ip x y) : Perp {x} B := .of_le (isCone_ray₂ x) E.cone_fixedSet (singleton_subset_iff.2 ⟨1, one_smul _ _⟩) f (by rintro _ rfl; exact p)
  (by rintro _ ⟨a, rfl⟩ y b; rw [coneInner_smul_left]; exact mul_nonpos_of_nonneg_of_nonpos a.2 (h y b))
theorem Free.drop (h : E.Free x) (o : E.Pos x) (f : c ∈ E.Fix) (p : 0 ≤ ip x c) : E.av (c ⊞₂ x) = c := by
  have m : 0 ≤ ip (E.av (c ⊞₂ x)) x := average_mem_of_closedConvex (closedConvex_setOf_le_inner₂ x 0) fun z a => by
    obtain ⟨y, b, rfl⟩ := orb_box f a
    rw [mem_setOf_eq, coneInner_comm]; exact (add_nonneg p (o y b)).trans (coneInner_box_superadditive _ _ _)
  have k := (h.perp (B := {c, E.av (c ⊞₂ x)}) (pair_subset f (E.average_mem_fix _)) (by rintro _ (rfl | rfl); exacts [p, m.trans_eq (coneInner_comm _ _)])).assoc.2.2.1
  rw [box_comm x, (E.norm_mean_le_and_inner_mean_eq_sq _).2] at k
  exact eq_of_sq (by linarith [inner_le_inner_average f (c ⊞₂ x), inner_box_self₄ c x, coneInner_comm c x, coneInner_comm c (c ⊞₂ x), coneInner_comm c (E.av (c ⊞₂ x))])
theorem average_mem_hull_orbit (E : IsometryFamily X) (x : X) : E.av x ∈ co (E.orb x) := average_mem_of_closedConvex (.of (co_closed _) (cone_convexHull _)) (sub_co _)
theorem co_step (s : σ ∈ E.S) (b : y ∈ co (E.orb x)) : σ y ∈ co (E.orb x) :=
  co_mono (A := σ '' E.orb x) (image_subset_iff.2 fun _ k => sub_co (E.orb x) (Orb.step s k)) ((co_image (E.iso σ s) _).ge (mem_image_of_mem σ b))
theorem mean_boxAdd_of_perp_orbit (f : c ∈ E.Fix) (p : Perp {c} (E.orb x)) : E.av (c ⊞₂ x) = c ⊞₂ E.av x := by
  have m : c ∈ co {c} := sub_co _ rfl
  refine mean_eq_of_inner_fixed_le (E.cone_fixedSet.box f (E.average_mem_fix x)) ?_ fun w a => (average_mem_of_closedConvex (p.cc (closedConvex_setOf_le_inner₂ w _)) (orb_le ⟨sub_co _ IsometryFamily.Orb.refl, le_refl (ip (c ⊞₂ x) w)⟩
    fun σ s y b => ⟨co_step s b.1, ?_⟩)).2
  · rw [(p.prod m m (sub_co _ IsometryFamily.Orb.refl) (E.average_mem_hull_orbit x)).2.1, nrm_box_sq, p _ m _ (E.average_mem_hull_orbit x), (E.norm_mean_le_and_inner_mean_eq_sq x).2, coneInner_self]; simp
  · have := (E.iso σ s).cone_inner_map_map (c ⊞₂ y) w
    rw [(E.iso σ s).box, f σ s, a σ s] at this
    exact b.2.trans this.ge
end IsometryFamily


end HadamardCones
