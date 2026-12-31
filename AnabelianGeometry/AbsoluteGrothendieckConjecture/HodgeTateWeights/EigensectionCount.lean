import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.EigensectionCount.Count
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SenOperator.TrivialModule
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SenOperator.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.Truncations.PureWeightEigenvector
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.RegularSingularSolutions.KernelSolutions
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.RegularSingularSolutions.PointClasses
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.KummerCharacters.LinearFactors
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.KummerCharacters.ImageLattice
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.GaussPoints.AlgebraicPointSection
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.GaussPoints.PointsOverZeros
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.PointSeparation.Main

namespace AbsoluteGrothendieck.CurveHodgeTateWeights
variable (p : ℕ) [Fact p.Prime]

theorem senMatrixExists_holds₂ : SenMatrixExists p := CurveSenOperator.senMatrixExists_proof p
theorem w85_End : End_Cut p := CurveSenOperator.senOperator_end p
theorem characterVectorIsSenEigenvector_holds : CharacterVectorIsSenEigenvector p := Js.theta_eigenvector_of_pure_weight
theorem sectionGivesEigensections_holds : SectionGivesEigensections p := EigensectionCount.dec_pt0 (characterVectorIsSenEigenvector_holds p)
theorem kernelSolutionsBound_holds : KernelSolutionsBound := RegularSingularSolutions.kernelSolutionsBound_proof
theorem w85_Cls : Cls_Cut p := RegularSingularSolutions.del_cls p
theorem kummer_statement_holds : Kum_Cut p := CurveKummerCharacters.kummerLinearFactors_holds p
theorem lattice_statement_holds : Lat_Cut p := CurveKummerCharacters.kummer_characters_image_lattice p
theorem section_statement_holds : Sct_Cut p := GaussPoints.section_of_algebraic_point p
theorem points_statement_holds : Pts_Cut p := GaussPoints.dep_pts p
theorem point_separation_holds : Sep_Cut p := PointSeparation₃.points_separated_by_forms p
theorem eigensection_count_holds : CoreStatement₂ p := EigensectionCount.dec_core (senMatrixExists_holds₂ p) (sectionGivesEigensections_holds p) kernelSolutionsBound_holds (w85_End p) (w85_Cls p) (kummer_statement_holds p)
  (lattice_statement_holds p) (section_statement_holds p) (points_statement_holds p) (point_separation_holds p)

end AbsoluteGrothendieck.CurveHodgeTateWeights
