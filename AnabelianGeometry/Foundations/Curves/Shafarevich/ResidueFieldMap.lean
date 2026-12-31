import AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero
import AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic
import AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroTame.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.FrobeniusDensity
import AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.Density
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.LevelsAndTraceFunctions
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.NumberFieldInstance
import AnabelianGeometry.Foundations.Curves.FixedFieldModel.LevelData
import AnabelianGeometry.Foundations.Curves.PicardTorsion.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.TorsionMarkings
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.ProSigmaTower
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.LimitAlongPlaces
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.Statements
import AnabelianGeometry.Foundations.Analysis.TorsionCharacterFunctions.BoundedFunctionsLattice
namespace PadicSections.G.ResidueLiftLayer

theorem nonempty_place_of_isFunField₃ {k F : Type} [Field k] [Field F] [Algebra k F]
    (h : PadicSections.B.IsFunField k F) : Nonempty (PadicSections.B.HPlace k F) := by
  obtain ⟨x, hx, -⟩ := h.2.1
  let R : Subring F := (algebraMap k F).range
  have hxR : x ∉ R := by
    rintro ⟨c, rfl⟩
    exact hx (isAlgebraic_algebraMap c)
  letI : Algebra k R := (algebraMap k F).rangeRestrict.toAlgebra
  have : IsScalarTower k R F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsIntegral k R := ⟨fun ⟨_, c, rfl⟩ => by
    have : (⟨algebraMap k F c, c, rfl⟩ : R) = algebraMap k R c := rfl
    rw [this]; exact isIntegral_algebraMap⟩
  have : IsIntegrallyClosedIn R F := by
    rw [isIntegrallyClosedIn_iff]
    refine ⟨Subtype.val_injective, fun {y} hy => ?_⟩
    have hyk : IsIntegral k y := isIntegral_trans (R := k) (A := R) y hy
    obtain ⟨c, hc⟩ := h.2.2 y hyk.isAlgebraic
    exact ⟨⟨algebraMap k F c, c, rfl⟩, hc⟩
  obtain ⟨V, hRV, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxR
  refine ⟨⟨V, fun c => hRV ⟨c, rfl⟩, fun hT => hxV ?_⟩⟩
  rw [hT]; trivial

open IsLocalRing

end PadicSections.G.ResidueLiftLayer
