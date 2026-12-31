import Functoriality.SmallRank.PadicGroups.SquareIntegrable.Segments
import Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.ZelevinskyTheorems
open NumberField IsDedekindDomain Matrix Filter
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.SquareIntegrableExponents
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep)
open SymmetricPowerDeduction.Loc
open WeilDeligneTheory hiding shift
open SymplecticTransfer hiding IndS dualP
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Jac
open AutomorphicRepresentationsGL.Red hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_cuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open AutomorphicRepresentationsGL.Lt hiding seg_rec sc_rec exists_segment_with_parameter seg_ex expo mem_iff sub_iff linked_iff not_linked_iff_unlinked
open AutomorphicRepresentationsGL.CM (good_iso)
variable {x : Pt} {ι : Type} [Fintype ι] [DecidableEq ι] {r : RecFun x}
theorem rk_of (W : WeilGroupTheorems) (P : LocalLanglandsGL) (Z : ZelevinskySegmentProducts) (Z7 : ZelevinskyGenericUnlinked) (x : Pt) : ReciprocityProperties x (rec' x) :=
  have R := isRec P x
  ⟨(W.laws x).dim_pos, R.iso, R.inj, R.dim, R.surj, Red.rec_tw W P, fun g _ _ => Lt.expo W P g, R.sc, R.seg, R.lang,
    fun n β π a h m => ((Z x n β π).2 a h m).2, _, (W.psi.std x).2, fun n ρ _ g => (Z7 x n ρ _ g (W.psi.std x).2).1⟩
variable (W : WeilGroupTheorems) (R : IsRec' x r)
include W R
end LocalHarmonicAnalysis.SquareIntegrableExponents
namespace LocalHarmonicAnalysis
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Lc SquareIntegrableExponents
theorem zelevinskySquareIntegrable_of_genericUnlinked (W : WeilGroupTheorems) (ht : LocalLanglandsGL) (z1 : ZelevinskySegmentProducts) (z97 : ZelevinskyGenericUnlinked) : ZelevinskySquareIntegrable := fun x ι _ _ ρ ne g =>
  core (rk_of W ht z1 z97 x) ne g
end LocalHarmonicAnalysis
