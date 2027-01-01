import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Models
import ArtinConjecture.SolubleLayers.SelmerGroups.Duality.TatePairingDefs
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing
import ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
open Filter Topology Matrix IsLocalRing
namespace ArtinSoluble.L.Crys
variable {Λ B R G ν : Type} [CommRing Λ] [CommRing B] [NormedCommRing R] [IsUltrametricDist R] [Algebra Λ R] [Algebra B R]
  [TopologicalSpace G] [Fintype ν] [DecidableEq ν]

variable (B R) in
def lattice (ε : {ε : ℝ // 0 < ε}) : Submodule B R where
  carrier := {x | ∀ a : B, ‖a • x‖ < ε}
  zero_mem' := by simp [ε.2]
  add_mem' x y a := by rw [smul_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (x a) (y a))
  smul_mem' c _ x a := by rw [smul_smul]; exact x _

theorem norm_lt_of_lattice {ε x} (h : x ∈ lattice B R ε) : ‖x‖ < ε := by simpa using h 1

theorem continuous_of_isCont [IsLocalRing Λ] (pt : IsPoint (algebraMap Λ R)) {f : G → R} (c : IsCont Λ f) : Continuous f := by
  obtain ⟨M, r, r0, r1, le⟩ := pt
  obtain ⟨_, ⟨s, rfl⟩, -, c⟩ := c
  refine Metric.continuous_iff'.2 fun t ε pos => ?_
  obtain ⟨n, hn⟩ := (s.eventually_all.2 fun x _ => (((tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1).const_mul M).mul_const ‖x‖).eventually_lt_const
    (u := ε) (by simpa)).exists
  refine (c n t).mono fun t' h => ?_
  rw [ringJacobson_eq_maximalIdeal] at h
  rw [dist_eq_norm]
  refine norm_lt_of_lattice (ε := ⟨ε, pos⟩) (Submodule.smul_le.2 (fun a ha x hx => ?_) h)
  refine (Submodule.span_le (p := (lattice Λ R ⟨ε, pos⟩).comap (LinearMap.lsmul Λ R a))).2 (fun x hx b => ?_) hx
  rw [LinearMap.lsmul_apply, smul_smul, Algebra.smul_def]
  exact (norm_mul_le_of_le (le n _ (Ideal.mul_mem_left _ _ ha)) le_rfl).trans_lt (hn x hx)

variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {S T : Set (Place p)} [CA.IsCNL Λ] [NormOneClass R] {ρ : MatRep K.toSubgroup ν R}

variable (Λ R) in
abbrev order : Subalgebra Λ R := Algebra.adjoin Λ (Submonoid.unitClosedBall R)

variable (Λ ρ S) in
structure AtPoint : Prop where
  point : IsPoint (algebraMap Λ R)
  rep : ρ.IsRep Λ S
  mem : ∀ g i j, ρ g i j ∈ order Λ R

namespace AtPoint

variable (a : AtPoint Λ S ρ)
include a

theorem mono (h : S ⊆ T) : AtPoint Λ T ρ := ⟨a.point, a.rep.mono h, a.mem⟩

end AtPoint
end ArtinSoluble.L.Crys
