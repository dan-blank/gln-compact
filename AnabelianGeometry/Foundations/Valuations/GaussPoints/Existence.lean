import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.PeriodModule
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.Sd4L_Set_A
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HR

variable {l n : ℕ} {F : Type} [Field F] (a : Fin n → Option F)

theorem alg_eq (c : F) : algebraMap F (MarkedLineTower l a) c = cM l a c := rfl

end PadicSections.G.Sd4L_Set_A
