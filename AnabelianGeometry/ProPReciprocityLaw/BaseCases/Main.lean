import AnabelianGeometry.ProPReciprocityLaw.BaseCases.Forms.Main
import AnabelianGeometry.ProPReciprocityLaw.BaseCases.Forms.Hasse
import AnabelianGeometry.ProPReciprocityLaw.BaseCases.Place
import AnabelianGeometry.ProPReciprocityLaw.BaseCases.Density.Main
import AnabelianGeometry.ProPReciprocityLaw.BaseCases.Symmetry.Main
import AnabelianGeometry.ProPReciprocityLaw.BaseCases.Theta.Main
import AnabelianGeometry.ProPReciprocityLaw.BaseCases.Transport.Main
import AnabelianGeometry.ProPReciprocityLaw.BaseCases.Span
import AbelianVarieties.PadicPeriodBound.SiegelFamilies.Discs.Classes


open MumfordTateTateForms.LG.LevelRing

namespace MainClauses.AnabelianReciprocity.ProP.Seeds

theorem transports_span : DenStmt :=
  spanStep placeStep (symmetryStep formsStep stabilizerStep hasseStep) densityStep
    (levelStep formsStep) (curveStep formsStep) (transportStep formsStep)

theorem seed : Seed := seedJoin_of (classStatement_of_moebius_of_velu PeriodBoundSiegelFamilies.fld) PeriodBoundSiegelFamilies.head2.2.2.2 transports_span

end MainClauses.AnabelianReciprocity.ProP.Seeds
