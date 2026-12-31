import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.Lemmas.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part14

noncomputable section
namespace ProPGrothendieck.SO.G
open Polynomial IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.T.K ProPGrothendieck.CurveTowers.C Filter
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
theorem isNonarchimedean_padicAlgClosure : IsNonarchimedean (NormedField.toAbsoluteValue (Qb p)) := IsUltrametricDist.norm_add_le_max
variable (p) in
def d0C : integralElementsSubring₂ (isNonarchimedean_padicAlgClosure (p := p)) →+* integralSeriesOverFiniteExtensions p := (PowerSeries.C.comp (Subring.subtype _)).codRestrict _ fun c =>
  ⟨⟨ℚ_[p]⟮c.1⟯, adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _), fun n => by
    rw [RingHom.comp_apply, PowerSeries.coeff_C]; split_ifs; exacts [mem_adjoin_simple_self _ _, zero_mem _]⟩, fun n => by
    rw [RingHom.comp_apply, PowerSeries.coeff_C]; split_ifs; exacts [c.2, by simp]⟩
end ProPGrothendieck.SO.G
