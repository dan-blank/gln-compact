import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.GeometricQuotientTowers

noncomputable section
namespace ProPGrothendieck.ProSigmaSurfaceGroups
open Subgroup
section
variable {Γ G : Type} [Group Γ] [TopologicalSpace Γ] [Group G] {p : ℕ} [hp : Fact p.Prime] {P : Set ℕ}

theorem primeSetResidualKernel_le_ker_of_card_eq_pow {n : ℕ} (e : Nat.card G = p ^ n) (t : Γ →* G) (o : IsOpen (t.ker : Set Γ)) : primeSetResidualKernel {p} {1} ≤ t.ker :=
  sInf_le ⟨inferInstance, o, fun q u v => (Nat.prime_dvd_prime_iff_eq u hp.1).1 (u.dvd_of_dvd_pow (n := n) (v.trans (by
    rw [index_ker, ← e]; exact card_subgroup_dvd_card _))), Set.singleton_subset_iff.2 (one_mem _)⟩

end

end ProPGrothendieck.ProSigmaSurfaceGroups
