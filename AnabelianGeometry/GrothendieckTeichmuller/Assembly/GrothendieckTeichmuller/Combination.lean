import AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasDelta.Part01
import AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasAlpha.Part01
import AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.Marking.Statement
import AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Cut
import AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalGauge.Statement
import AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasDelta.Part14
import AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopLemmas.Cut
import AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part03
import AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Part03
import AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part03

namespace PadicSections.GrothendieckTeichmullerTheory

theorem EquivariantTuples.all_of (l : BaseFacts) (rp : EquivariantTuples.RootsDescendAlongEmbedding) (pa : EquivariantTuples.PartnersExist) (mo : EquivariantTuples.EquivarianceMonotone) (sq : EquivariantTuples.PartnerSquare) (gp : EquivariantTuples.SectionsFromFibres) (cl : EquivariantTuples.CuspLoopPartners)
    (fz : EquivariantTuples.FZ) (ws : EquivariantTuples.WeakImpliesStrongEquivariance) (q1 : EquivariantTuples.Q1) (q2 : EquivariantTuples.Q2) (e1 : EquivariantTuples.E1) (hq : EquivariantTuples.EquivarianceConclusion) (he : EquivariantTuples.GaloisActionAuxStatement) :
    EquivariantTuples.EquivarianceFacts ∧ TeichmullerClauseB ∧ InverseLimitImplication :=
  have k : EquivariantTuples.EquivarianceFacts := ⟨rp, mo, pa, sq, gp⟩
  ⟨k, hq l.b k cl fz ws l.ge l.lim q1 q2, he l.b k cl fz ws l.ge l.lim e1 q2⟩

theorem ProfiniteEndomorphisms.all_of (b : Base) (k : EquivariantTuples.EquivarianceFacts) (zc : ProfiniteEndomorphisms.GaugeChainBound) (zr : ProfiniteEndomorphisms.RestrictionAlongFieldMap) (hz : ProfiniteEndomorphisms.ZornGaugeExtension) (b1 : ProfiniteEndomorphisms.B1) (b2 : ProfiniteEndomorphisms.B2)
    (b3 : ProfiniteEndomorphisms.B3) (f1 : ProfiniteEndomorphisms.F1) (f2 : ProfiniteEndomorphisms.F2) (he : ProfiniteEndomorphisms.EndomorphismParameterChoice) : ZornStep ∧ EndomorphismStatement :=
  ⟨hz b zc zr, he b k b1 b2 b3 f1 f2⟩

theorem TowerInjectivity.all_of (b : Base) (wn : TowerInjectivity.WindingOfPointRatio) (gc : TowerInjectivity.GenerationByOpenCover) (cy : TowerInjectivity.PuncturedConvexSetLoops) (hs : TowerInjectivity.HS) (co : TowerInjectivity.LargeLoopCentraliser) (i1 : TowerInjectivity.I1)
    (i2 : TowerInjectivity.I2) (i3 : TowerInjectivity.I3) (hi : TowerInjectivity.InjectivityInduction) : TowerInjectivityStatement := hi b wn (hs b gc cy) co i1 i2 i3

end PadicSections.GrothendieckTeichmullerTheory
