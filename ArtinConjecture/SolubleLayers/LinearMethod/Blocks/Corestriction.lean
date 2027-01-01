import Mathlib
open Topology
namespace ArtinSoluble.L.Blk.Corestriction₃
variable {R G U M N : Type} [CommRing R] [Group G] [Group U] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (a : Representation R G M) (φ : U →* G)

theorem exists_out (x : G) : ∃ u, (x : G ⧸ φ.range).out = x * φ u := by
  obtain ⟨⟨_, u, rfl⟩, e⟩ := QuotientGroup.mk_out_eq_mul φ.range x
  exact ⟨u, e⟩

variable [Fintype (G ⧸ φ.range)]

theorem sum_mul (f : G → M) (h : ∀ x u, f (x * φ u) = f x) (g : G) : ∑ q : G ⧸ φ.range, f (g * q.out) = ∑ q : G ⧸ φ.range, f q.out :=
  Fintype.sum_bijective _ (MulAction.bijective g) _ _ fun q => (exists_out φ (g * q.out)).elim fun u e => by
    rw [← h _ u, ← e]; exact congrArg (f ·.out) (MulAction.Quotient.mk_smul_out _ g q)

theorem trace_cob (e : M →+ M) (eq : ∀ u m, e (a (φ u) m) = a (φ u) (e m)) {z : G → M} (hz : ∀ g h, z (g * h) = z g + a g (z h)) (m : M)
    (hm : ∀ u, e (z (φ u)) = a (φ u) m - m) : ∃ y, ∀ g, a g y - y = ∑ q : G ⧸ φ.range, a q.out (e (a q.out⁻¹ (z g))) := by
  refine ⟨∑ q : G ⧸ φ.range, a q.out (e (z q.out⁻¹) + m), fun g => ?_⟩
  nth_rw 1 [← sum_mul φ (fun x => a x (e (z x⁻¹) + m)) (fun x u => by
    rw [mul_inv_rev, ← map_inv, hz, map_add e, hm, eq]; simp; abel) g⁻¹]
  rw [map_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun q _ => by simp [hz]

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace U] [TopologicalSpace M] [IsTopologicalAddGroup M] [TopologicalSpace N]
  (o : IsOpenEmbedding φ) (ct : ∀ g, Continuous (a g))
include o ct

end ArtinSoluble.L.Blk.Corestriction₃
