import AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.LevelGenerators

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion IntermediateField
open AbsoluteGrothendieck.L0 (Qb chi form GaussField₂)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base Arith)
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] {T : BranchedGaloisCover (Qb p) G} {X : Base p}

theorem tower_embedding_algebraMap (R : TowerInAlgebraicClosure₂ T) (c : Qb p) : R.ι (algebraMap (Qb p) _ c) = algebraMap (Qb p) _ c := by
  rw [← R.j.commutes, R.ovr, ← IsScalarTower.algebraMap_apply]

theorem constant_action_unique (R : TowerInAlgebraicClosure₂ T) {τ : RingAut (AlgebraicClosure R.M)} {σ σ' : padicAbsGaloisGroup p}
    (h : ∀ c, τ (algebraMap (Qb p) _ c) = algebraMap (Qb p) _ (σ c)) (h' : ∀ c, τ (algebraMap (Qb p) _ c) = algebraMap (Qb p) _ (σ' c)) :
    σ = σ' := AlgEquiv.ext fun c => (algebraMap (Qb p) (AlgebraicClosure R.M)).injective ((h c).symm.trans (h' c))

variable {A : Arith X} {q : X.F →* G} {R : TowerInAlgebraicClosure₂ T}

end ProPGrothendieck.MetabelianQuotients
