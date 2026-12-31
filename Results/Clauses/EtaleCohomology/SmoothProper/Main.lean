import Results.Clauses.EtaleCohomology.SmoothProper.Resolution
import Results.Clauses.EtaleCohomology.SmoothProper.ProjectiveModification
import Results.Clauses.EtaleCohomology.SmoothProper.DisjointUnion
import Results.Clauses.EtaleCohomology.SmoothProper.ModificationBaseExtension
import Results.Clauses.EtaleCohomology.SmoothProper.RetractionUniqueness
import Results.Clauses.EtaleCohomology.SmoothProper.FiniteLevelRetraction
import Results.Clauses.EtaleCohomology.SmoothProper.InverseLimitRetraction
import Results.Clauses.EtaleCohomology.SmoothProper.AdicRetraction
import Results.Clauses.EtaleCohomology.SmoothProper.MatrixSummand
import Results.Clauses.EtaleCohomology.SmoothProper.WeightMonodromySummands
import Results.Clauses.EtaleCohomology.SmoothProper.LocalWeightMonodromy
import Results.Clauses.EtaleCohomology.SmoothProper.DeRhamPure
import Results.Clauses.EtaleCohomology.SmoothProper.PadicSummands
import Results.Clauses.EtaleCohomology.Mixed.OpenClosedFunctors
import Results.Clauses.EtaleCohomology.Mixed.RelativeCohomologyFunctoriality
import Results.Clauses.EtaleCohomology.Mixed.Semipurity
import Results.Clauses.Schemes.Modifications.OpenInSmoothProjective
import Results.Clauses.EtaleCohomology.Mixed.Filtrations
import Results.Clauses.EtaleCohomology.Mixed.InverseLimits
import GaussianModel.RankTwo.SupplementaryTheorems


open MainClauses.ArithmeticGeometry.Mixed

namespace MainClauses.ArithmeticGeometry.Proper

theorem modification : St_Modification := SchemeModifications.modification' BlowUps.chow resolution baseChange_laws

theorem retraction : St_Retract :=
  have t := towerLimitLaws_holds filt
  have h := hrs subs
  retract t (cover baseChange_laws modification union) extend (level (unique subs h baseChange_laws (semi baseChange_laws (semiAffine baseChange_laws)))) (limit t)

theorem weightMonodromy : WeightMonodromy :=
  have w := Collection.Top.weightMonodromy
  have s := summand retraction
  ⟨overPAdic s away w.1, jannsen s atP w.2.1 w.2.2.2.2.2, global s atP w.2.2.2.1, fun _ _ _ _ _ h => ⟨h.1, h.isProper⟩⟩

end MainClauses.ArithmeticGeometry.Proper
