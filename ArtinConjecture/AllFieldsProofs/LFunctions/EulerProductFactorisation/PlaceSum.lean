import ArtinConjecture.AllFieldsProofs.LFunctions.EulerProductFactorisation.PlaceSumStatement
import Functoriality.SmallRank.LFunctions.DirichletSeriesPositivity.Places
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical

namespace ArtinAllFieldsProofs.Z.B

theorem headPlaceSum_holds : ArtinAllFieldsProofs.Z.B.HeadPlaceSum := by
  unfold ArtinAllFieldsProofs.Z.B.HeadPlaceSum
  intro K _ _ σ hσ
  exact (DirichletSeriesPositivity.ideal_summable K hσ).comp_injective
    (i := fun w : HeightOneSpectrum (𝓞 K) => w.asIdeal) fun a b h => HeightOneSpectrum.ext h

end ArtinAllFieldsProofs.Z.B
