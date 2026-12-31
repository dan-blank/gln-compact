import ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Points.NullstellensatzLattice
import ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Points.AxLemma

noncomputable section
open Filter Topology

namespace ArtinSoluble.L.BerkovichSpaces.BerkovichPoints
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Algebra ℂ_[p] R]

open Polynomial in
theorem ax_field (k : Type) [NontriviallyNormedField k] [CompleteSpace k] [IsUltrametricDist k] [NormedAlgebra ℂ_[p] k] {Ω : Geo p}
    [NormedAlgebra k Ω] [IsScalarTower ℂ_[p] k Ω] {s c : Ω} (c0 : 0 < ‖c‖)
    (h : ∀ (F : Geo p) (i j : Ω →ₐ[ℂ_[p]] F), (∀ a, ‖i a‖ = ‖a‖) → (∀ a, ‖j a‖ = ‖a‖) →
      (∀ a, i (algebraMap k Ω a) = j (algebraMap k Ω a)) → dist (i s) (j s) < ‖c‖) : ∃ a, dist s (algebraMap k Ω a) ≤ p ^ 2 * ‖c‖ := by
  have key {a b : Ω} (e : ∀ P : k[X], ‖aeval a P‖ = ‖aeval b P‖) : ∃ r < ‖c‖, dist s b ≤ max r (dist s a) := by
    obtain ⟨F, i, j, hi, hj, e⟩ := amalgamate ((aeval (R := k) a).restrictScalars ℂ_[p]) ((aeval (R := k) b).restrictScalars ℂ_[p]) (Pt.ext e)
    refine ⟨_, h F j i hj hi fun a => by simpa using (e (.C a)).symm, ?_⟩
    rw [← (AddMonoidHomClass.isometry_of_norm j hj).dist_eq, ← (AddMonoidHomClass.isometry_of_norm i hi).dist_eq, show i a = j b by simpa using e X]
    exact IsUltrametricDist.dist_triangle_max ..
  obtain ⟨a, ha, d⟩ : ∃ a, IsIntegral k a ∧ dist s a ≤ ‖c‖ := by
    by_contra! n
    obtain ⟨r, lt, le⟩ := @key s (s + c) fun P => by
      rw [norm_aeval, norm_aeval, Multiset.map_congr rfl]
      intro a ha
      have := n a (IsAlgebraic.isIntegral ⟨P, mem_aroots.1 ha⟩)
      simp only [dist_eq_norm] at this ⊢
      rw [add_sub_right_comm, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne', max_eq_left this.le]
    simp [lt.not_ge, c0.not_ge] at le
  refine (ax_lemma p ha c0 fun b hb => ?_).imp fun z => dist_le (d.trans
    (le_mul_of_one_le_left c0.le (one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).pos))))
  obtain ⟨r, lt, le⟩ := key (norm_conj ha hb)
  exact dist_le (dist_comm s a ▸ d) (le.trans (max_le lt.le d))

end ArtinSoluble.L.BerkovichSpaces.BerkovichPoints
