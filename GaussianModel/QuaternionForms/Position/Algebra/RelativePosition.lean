import GaussianModel.QuaternionForms.Position.Variety.ConeCovering
import GaussianModel.QuaternionForms.Position.QuotientsAndSubgroups.Places

noncomputable section
namespace QuaternionForms.Position
open Set Function Filter Topology MeasureTheory Walls Quaternion
open scoped ENNReal

variable {F D B R ι : Type} [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [NRing R] [NRing B]
  {d : Const F →ᵣ R} {c : Const F →ᵣ B} {S : Scaling F D} (Δ : Disc S) (Z : Shape D)

def rel (p : Pt R) (x z : Point d) : ℍ := Classical.epsilon fun q => ∃ a, Δ.PlacesAt Z (ConfigurationRing.var F) (conf p ![x, z]) a ∧ q = (a 1)⁻¹ * a 0

variable {Δ Z} {p : Pt R} {x z : Point d} {P : Profile D}

variable (o : Δ.Obeys Z) (r : Z.Rigid)
include o r

end QuaternionForms.Position
