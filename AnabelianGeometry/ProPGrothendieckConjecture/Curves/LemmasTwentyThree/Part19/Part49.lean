import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part19
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.FreeBasis
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part05
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part17
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.MovingCuspExistence
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalFibres.PlacesBaseChange
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CappedLevelSteps
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part40
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part45
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Lemmas

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T Subgroup MulAction
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup)
open AbsoluteGrothendieck.L0 (Qb)
theorem part19_lemma3 {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CommGroup A] [TopologicalSpace A] [ContinuousMul A] {H : Subgroup G} [H.FiniteIndex] (o : IsOpen (H : Set G)) {l : H →* A} (c : Continuous l) : Continuous l.transfer := by
  have := QuotientGroup.discreteTopology o
  refine Continuous.congr ?_ fun g => (l.transfer_def default g).symm
  refine continuous_finsetProd _ fun q _ => c.comp (Continuous.subtype_mk (continuous_const.mul ?_) _)
  simp only [smul_apply_eq_smul_apply_inv_smul]
  exact continuous_id.mul (continuous_subtype_val.comp ((continuous_of_discreteTopology (α := G ⧸ H)).comp (continuous_inv.smul continuous_const)))
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {γ r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q)
end ProPGrothendieck.CurveTowers.W
