import ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.Hypotheses
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF

instance gMeas (x : LocalCorrespondence.LF) (n : ℕ) : MeasurableSpace (x.G n) := borel _

end ArtinGalois.EllipticWhittakerLocal
