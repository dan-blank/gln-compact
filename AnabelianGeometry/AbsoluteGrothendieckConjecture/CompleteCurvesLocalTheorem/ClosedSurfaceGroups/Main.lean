import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerAssembly
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.AbelRelation.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.CommutatorClass.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.UniversalNorms.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.UniversalNorms.CofinalityAndRank
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.SectionBlock.Main

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
variable (p : ℕ) [Fact p.Prime]

theorem surface_smallSubgroupCleanQuotientRankThree : LevelTower.SmallSubgroupCleanQuotientRankGeThree p := UniversalNorms.smallSubgroupCleanQuotientRankThree_holds₂ p
theorem surface_rankFormula : TowerFormsPoints.RankFormula p := UniversalNorms.rankFormula_holds₄ p

variable {p} (h : ClassHypotheses₂ p)
include h
theorem completeCurveLocalTheorem₂_S0 : NoUniversalUnramifiedNorm p := UniversalNorms.no_universal_unramified_norm p h
theorem completeCurveLocalTheorem₂_Cof : CofinalityStatement p := UniversalNorms.cofinality_of_levels p h (completeCurveLocalTheorem₂_S0 h)
theorem completeCurveLocalTheorem₂_R1 : LevelEtaRankOne p := R1.r1_R1 p h (completeCurveLocalTheorem₂_S0 h)
theorem completeCurveLocalTheorem₂_I : W80.I_Cut p := I.commutator_class_moved₂ p h (completeCurveLocalTheorem₂_S0 h)
theorem completeCurveLocalTheorem₂_Vis : W80.EveryPointVisible p := top_Vis h (completeCurveLocalTheorem₂_R1 h) (completeCurveLocalTheorem₂_I h)
theorem completeCurveLocalTheorem₂_AB0 : AbelRelation p := AbelRelation₃.abelRelationClosed_holds p h
theorem completeCurveLocalTheorem₂_ABg : AnyGenusAbelChow.AbelRelationAnyGenus p := abelRelationAnyGenus_of_abelRelation₄ h (completeCurveLocalTheorem₂_R1 h) (completeCurveLocalTheorem₂_AB0 h)
theorem completeCurveLocalTheorem₂_ChowG : AnyGenusAbelChow.ChowFormAnyGenus p := chowFormAnyGenus_of_abelRelation₄ h (completeCurveLocalTheorem₂_R1 h) (completeCurveLocalTheorem₂_AB0 h)
theorem completeCurveLocalTheorem₂_Pt : SectionGivesBlock₂ p := SectionBlock.exists_block_of_section p h
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q
