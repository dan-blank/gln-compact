import ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.HidaTower.Main
import ArtinConjecture.GaloisFields.Statements.HidaSlices.DatumForms
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.X.Fr
open ArtinGalois.Fam

theorem towHida_of [CanP] (hT : BaseChangeTowerProperties) (br : ArtinGalois.IntegralGeneratorsFiniteness.CoefficientExtensionFiniteSpan) (dim : ArtinGalois.HidaTowerFiniteness.DimPos) (nf : ArtinGalois.HidaTowerFiniteness.NormFin) (hS : WeightRingProperties) (lev : ArtinGalois.ZZ.TensoredComplexIsLevel) (lat : ArtinGalois.ZZ.CommensurableTensorLatticeExists)
    (h51 : InterpolatingComplexExists) (h53 : SpecializedCohomologyLowDegrees) (dat : ArtinGalois.HidaTowerDatumForms.DatForm) : ArtinGalois.FiniteOrderLevelPoints.TowHida := by
  refine TowHida.towHida hT br dim nf hS lev lat h51 h53 fun J D A R ok => (dat J D A R ok).mono ?_
  rintro m ⟨D', L, e, -, -, -, fi, -, ram, nn, hnn, -, o, f⟩
  exact ⟨D'.lv nn hnn, ⟨L.ν, L.cont⟩, e, L.reach, o, fi, ram, f⟩

end ArtinSoluble.X.Fr
