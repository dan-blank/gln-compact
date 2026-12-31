import Mathlib
import AnabelianGeometry.Foundations.ProfiniteGroups.CentralLifting.DatumAxioms
import AnabelianGeometry.Foundations.FundamentalGroups.Transport.Automorphisms
import AnabelianGeometry.Foundations.FundamentalGroups.TowerInstance.Constants
import AnabelianGeometry.Foundations.Families.CurveModels.ProperCaseReduction
import AnabelianGeometry.Foundations.Families.DecompositionAction.Existence
import AnabelianGeometry.Foundations.Families.MarkedCurves.LiftExists
import AnabelianGeometry.Foundations.FundamentalGroups.Markings.FrobeniusCuspClasses
import AnabelianGeometry.Foundations.Families.MarkedCurves.Family
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Main
import AnabelianGeometry.Foundations.FundamentalGroups.CanonicalGenerators.CyclotomicAction
import AnabelianGeometry.Foundations.FundamentalGroups.CanonicalGenerators.UniqueRoot
import AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.TowerMonotone
import AnabelianGeometry.Foundations.GaloisCohomology.InducedModules.Main
import AnabelianGeometry.Foundations.GaloisCohomology.GradedLimit.InducedFactoring
import AnabelianGeometry.Foundations.GaloisCohomology.CrossedHomomorphisms.FiniteLevel
import AnabelianGeometry.Foundations.GaloisCohomology.InverseLimit.ContinuousProjections

noncomputable section

namespace PadicSections
namespace G
namespace OnePointDatumRestriction

open B FrattiniFrame

section gen

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem dat (S : Set (HPlace k L)) (x : HPlace k L) (hT : twTowHyp k L A l S) (hS : ∀ V, V ∉ S)
    (z : ℕ → k) (hz : twRoots k l z) (S' : Set (HPlace k L)) (hS' : S' = insert x S)
    (W : towerPlace k L A l S') (hW : W.1.comap (algebraMap L _) = x.1) :
    ∃ (D : SdDatum l) (e : D.E ≃ₜ* towerGaloisGroup₂ k L A l S') (eb : DatumQuotientGroup D ≃ₜ* towerGaloisGroup₂ k L A l S),
      D.r = 0 ∧ LfSdAx D ∧
      (∀ g : D.E, IsRes l (e g) (eb (QuotientGroup.mk g))) ∧
      twCan z W (e D.de) ∧ twStab W = (Subgroup.zpowers (e D.de)).topologicalClosure := by
  subst hS'
  obtain ⟨D, e, hr, eb, hres, hc, -, hst, -, -, h1, h2, h3, h4⟩ := twDatumC_final k L A l S x hT (hS x) z hz W hW 0
    Fin.elim0 (fun i => i.elim0) (fun V hV => absurd hV (hS V))
  exact ⟨D, e, eb, hr, ⟨h1, h2, h3, h4⟩, fun g y y' hy => hres g y y' hy, hc, hst⟩

end gen

end OnePointDatumRestriction
end G
end PadicSections
