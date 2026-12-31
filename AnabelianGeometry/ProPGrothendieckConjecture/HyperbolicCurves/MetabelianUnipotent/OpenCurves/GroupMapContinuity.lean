import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.CohomologyCoordinates
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.MapOnFunctions
import AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.CurveOpenSubgroups

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {P Q : Type} [Group P] [TopologicalSpace P] [T2Space P] [Group Q] [TopologicalSpace Q] {M M' : IntermediateField (Qb p) X.Ω} {C C'} {k : ProPGrothendieck.Ge M →* P} {k' : ProPGrothendieck.Ge M' →* Q}
theorem exists_finset_dense_closure_of_Gh [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] (G : IsProPCurveGroup p C k) : ∃ D : Finset P, Dense (Subgroup.closure (D : Set P) : Set P) := by
  obtain ⟨-, ⟨D, hD⟩, -⟩ := curveProP_openSubgroups_holds p P _ _ M C k G.1 (qt_of_gh G)
  exact ⟨D, fun x => hD.ge trivial⟩
end
end ProPGrothendieck.HyperbolicCurves
