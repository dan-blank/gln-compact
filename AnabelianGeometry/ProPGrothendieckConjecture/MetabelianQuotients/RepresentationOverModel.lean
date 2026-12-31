import AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.Statements
import AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.LevelGenerators
import AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.ActionUpToInner

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion IntermediateField
open AbsoluteGrothendieck.L0 (Qb chi form GaussField₂)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base Arith)
section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] {T : BranchedGaloisCover (Qb p) G} {X : Base p} {A : Arith X} {q : X.F →* G}
theorem additive_map_conj_eq₂ {F R : Type} [Group F] [AddCommGroup R] {w : F → R} (h : ∀ v ∈ (⊤ : Subgroup F), ∀ v' ∈ (⊤ : Subgroup F), w (v * v') = w v + w v')
    (u v : F) : w (u * v * u⁻¹) = w v := by
  have h1 := h (u * v * u⁻¹) trivial u trivial
  rw [inv_mul_cancel_right, h u trivial v trivial, add_comm] at h1
  exact (add_right_cancel h1).symm
end
end ProPGrothendieck.MetabelianQuotients
