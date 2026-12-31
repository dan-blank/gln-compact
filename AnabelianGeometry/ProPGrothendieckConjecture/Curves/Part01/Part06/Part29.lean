import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part06
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part12
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part09
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part14
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Polynomial
open AbsoluteGrothendieck.L0 (Qb)

theorem exists_mem_normalizer_pow_mem_of_lt {p : ℕ} [hp : Fact p.Prime] (Y : ProPGrothendieck.CurveTowers.A.P.Su p) (O O' : Subgroup Y.Q) (h' : IsOpen (O' : Set Y.Q)) (hl : O' < O) :
    ∃ d ∈ O, d ∉ O' ∧ d ∈ Subgroup.normalizer (O' : Set Y.Q) ∧ d ^ p ∈ O' := by
  classical
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one h' O'.one_mem
  obtain ⟨e, he⟩ := Y.pro N.toOpenSubgroup
  have hq : ∀ d : Y.Q, d ^ p ^ e ∈ N.toSubgroup := fun d => he ▸ Subgroup.pow_index_mem N.toSubgroup d
  have : Finite (Y.Q ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  let π := QuotientGroup.mk' N.toSubgroup
  have hP : IsPGroup p (Y.Q ⧸ N.toSubgroup) := fun a => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    exact ⟨e, (QuotientGroup.eq_one_iff (g ^ p ^ e)).2 (hq g)⟩
  have hk : π.ker ≤ O' := by rw [QuotientGroup.ker_mk']; exact hN
  have m : ∀ d, π d ∈ O'.map π ↔ d ∈ O' := fun d => by
    rw [← Subgroup.mem_comap, Subgroup.comap_map_eq_self hk]
  have := (hP.to_subgroup (O.map π)).isNilpotent
  have h1 : (O'.map π).subgroupOf (O.map π) < ⊤ := lt_top_iff_ne_top.2 fun h => hl.not_ge fun d hd =>
    (m d).1 (Subgroup.subgroupOf_eq_top.1 h ⟨d, hd, rfl⟩)
  obtain ⟨⟨_, u, uO, rfl⟩, hu, hu'⟩ := SetLike.exists_of_lt (Group.normalizerCondition_of_isNilpotent _ h1)
  have un : u ∈ Subgroup.normalizer (O' : Set Y.Q) := Subgroup.mem_normalizer_iff.2 fun a => by
    by_cases ha : a ∈ O
    · have := Subgroup.mem_normalizer_iff.1 hu ⟨π a, a, ha, rfl⟩
      rw [← m, ← m, map_mul, map_mul, map_inv]
      exact this
    · exact iff_of_false (fun h => ha (hl.le h)) fun h => ha (by
        simpa [mul_assoc] using O.mul_mem (O.mul_mem (O.inv_mem uO) (hl.le h)) uO)
  have h2 : ∃ k, u ^ p ^ k ∈ O' := ⟨e, hN (hq u)⟩
  have h3 : Nat.find h2 ≠ 0 := fun h => hu' ((m u).2 (by simpa [h] using Nat.find_spec h2))
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h3
  have h5 := Nat.find_spec h2
  rw [hk, Nat.pow_succ, pow_mul] at h5
  exact ⟨_, O.pow_mem uO _, Nat.find_min h2 (m := k) (by omega), pow_mem un _, h5⟩

end ProPGrothendieck.CurveTowers.A.P
