import Functoriality.SmallRank.Assembly.EndTheorems.Part02
import Functoriality.SmallRank.Assembly.CMFields.Main02
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.WeightMonodromyVariants
import Functoriality.SmallRank.Statements.FontaineMazur.Main
import Functoriality.SmallRank.GaloisRepresentations.ResiduallyIrreducible.Adequacy
import Functoriality.SmallRank.EllipticCurves.Conductor.LevelEqualsConductor
set_option backward.isDefEq.respectTransparency false
namespace BundledImplications
structure A2 : Prop where
  ga1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary
  intL : _root_.ArtinSatoTate.GodementJacquetLFunction₂
  inn : _root_.AutomorphicTensorProduct.In
  gl2 : _root_.GT.Main
  smf : _root_.TotallyRealFunctoriality.SmallExponentRigidity
  gal : _root_.PolarisedDeformation.GaloisRepresentationAtSplitPlace
  att : _root_.PolarisedDeformation.K.At
  basicInputs : _root_.PolarisedDeformation.ChainHypotheses
  inp : _root_.LocalLanglandsCorrespondence.GlobalFamilyInputs
  op : _root_.TotallyRealFunctoriality.Open
  supercuspidalCorrespondence₃ : _root_.AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists
  tensor : _root_.TensorProductLocalParameters.T2 ∧ _root_.TotallyRealFunctoriality.SatakeTensorOverCMFields
  cx : _root_.TotallyRealAndCMFunctoriality.FunctorialityTheorems
  b3 : _root_.RamanujanSelberg.B3
  jacB : _root_.RamanujanSelberg.JacquetTemperedCasselmanBound
  thmC : _root_.RamanujanSelberg.TotallyRealFunctorialityTheorem
  parU : _root_.RamanujanSelberg.UnramifiedParameterSatakeMatch
  onePar : ∀ [Fact _root_.AutomorphicRepresentationsGL.CharCusp] (x : _root_.WeilDeligneTheory.Pt), _root_.AutomorphicRepresentationsGL.Cusp.par x (_root_.AutomorphicRepresentationsGL.Hecke.one x.k).cusp = ({((_root_.WeilDeligneTheory.trivialIrreducibleWeilCharacter x.k x.P, 0), 0)} : _root_.WeilDeligneTheory.Par x)
  allRankTwoTempered₂ : ∀ {K : Type} [Field K] [NumberField K], _root_.NumberField.IsTotallyReal K ∨ _root_.NumberField.IsCMField K → _root_.GT.AllRankTwoTempered K
  fourfoldConjunction : ∀ (F : Type) [Field F] [NumberField F] [_root_.NumberField.IsTotallyReal F], _root_.RamanujanSelberg.R2 F ∧ _root_.RamanujanSelberg.R3' F ∧ _root_.RamanujanSelberg.R4 F ∧ _root_.RamanujanSelberg.R3u F
end BundledImplications
theorem BundledImplications.K.ga1 (h : _root_.BundledImplications.A2) : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary := h.ga1
theorem BundledImplications.K.AuxiliaryResults.intL (h : _root_.BundledImplications.A2) : _root_.ArtinSatoTate.GodementJacquetLFunction₂ := h.intL
theorem BundledImplications.K.tensorProduct_hypotheses_of (h : _root_.BundledImplications.A2) : _root_.AutomorphicTensorProduct.In := h.inn
theorem BundledImplications.K.lifting_auxiliary_second_of (h : _root_.BundledImplications.A2) : _root_.PolarisedDeformation.K.At := h.att
theorem BundledImplications.K.LL.LocalLanglandsResults.op (h : _root_.BundledImplications.A2) : _root_.TotallyRealFunctoriality.Open := h.op
theorem BundledImplications.K.LL.LocalLanglandsResults.supercuspidalCorrespondenceExists_of_bundle (h : _root_.BundledImplications.A2) : _root_.AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists := h.supercuspidalCorrespondence₃
theorem BundledImplications.K.LL.LocalLanglandsResults.tensor (h : _root_.BundledImplications.A2) : _root_.TensorProductLocalParameters.T2 ∧ _root_.TotallyRealFunctoriality.SatakeTensorOverCMFields := h.tensor
theorem BundledImplications.K.main_theorem_of_hypothesis (h : _root_.BundledImplications.A2) : _root_.TotallyRealAndCMFunctoriality.FunctorialityTheorems := h.cx
theorem BundledImplications.K.BundledLowRankResults.parU (h : _root_.BundledImplications.A2) : _root_.RamanujanSelberg.UnramifiedParameterSatakeMatch := h.parU
