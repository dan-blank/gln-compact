import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.HodgeTateLatticeBase.Bound

namespace AbsoluteGrothendieck.MultivariableSenOperator.Base

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem padicInertia_eq_one_of_smul_eq (σ : padicInertiaSubgroup p) (hσ : ∀ x : ℂ_[p], σ • x = x) : σ = 1 :=
  Subtype.ext (padicAbsGalois_eq_one_of_forall_smul_eq (σ : padicAbsGaloisGroup p) hσ)

end

end AbsoluteGrothendieck.MultivariableSenOperator.Base
