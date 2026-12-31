import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.Dichotomy.NormsOrDependent
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.Coinduction
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.Norm

noncomputable section
namespace ProPGrothendieck.SO.U
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SurfaceGroupFreeCover ProPGrothendieck.SO.C Multiplicative
variable {p : ℕ} [hp : Fact p.Prime] {Φ G : Type} [Group Φ] [Group G]
theorem corestriction_comap {M : Type} [AddCommGroup M] (φ : Φ →* G) {A C : Subgroup G} (s : ∀ a ∈ A, ∃ z, φ z = a) {β : G → M} {z : Φ} (h : ∀ a ∈ A, ∀ c ∈ C, β (c⁻¹ * (a⁻¹ * φ z * a) * c) = β (a⁻¹ * φ z * a)) :
    cor (A.comap φ) (C.comap φ) (fun y => β (φ y)) z = cor A C β (φ z) := by
  refine finsum_eq_of_bijective (fun q => ((⟨_, q.out.2⟩ : A) : A ⧸ C.subgroupOf A)) ⟨fun q q' e => ?_, fun q => ?_⟩ fun q => ?_
  · rw [← q.out_eq', ← q'.out_eq']
    exact QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf] using QuotientGroup.eq.1 e)
  · obtain ⟨y, e⟩ := s _ q.out.2
    refine ⟨(⟨y, show φ y ∈ A from e ▸ q.out.2⟩ : A.comap φ), ?_⟩
    obtain ⟨c, k⟩ := QuotientGroup.mk_out_eq_mul ((C.comap φ).subgroupOf (A.comap φ)) ⟨y, show φ y ∈ A from e ▸ q.out.2⟩
    refine Eq.trans (QuotientGroup.eq.2 ?_) (QuotientGroup.out_eq' q)
    show (φ (Subtype.val (Quotient.out _)))⁻¹ * q.out.1 ∈ C
    rw [k]
    show (φ (y * c.1.1))⁻¹ * q.out.1 ∈ C
    rw [map_mul, e, mul_inv_rev, inv_mul_cancel_right]
    exact inv_mem (c.2 : φ c.1.1 ∈ C)
  · obtain ⟨c, e⟩ := QuotientGroup.mk_out_eq_mul (C.subgroupOf A) ⟨_, q.out.2⟩
    rw [e]
    refine .trans ?_ ((h _ q.out.2 _ c.2).symm.trans (congrArg β (show _ = (φ q.out.1 * c.1.1)⁻¹ * φ z * (φ q.out.1 * c.1.1) by simp [mul_assoc])))
    simp only [map_mul, map_inv]
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] {N : Subgroup G} {U : ℕ → Subgroup G} (T : IsCofinalOpenNormalTower N U)
include T
end ProPGrothendieck.SO.U
