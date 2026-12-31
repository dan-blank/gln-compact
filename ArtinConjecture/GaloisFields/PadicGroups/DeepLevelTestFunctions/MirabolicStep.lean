import ArtinConjecture.GaloisFields.PadicGroups.DeepLevelTestFunctions.ColumnSupport
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.a5_avg
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.WhittakerUnipotentIntegral₂
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem Near.one {r : ℝ} (hr : 0 ≤ r) : Near (1 : x.G n) r := fun i k => by simpa using hr

end ArtinGaloisProofs.a5_avg
