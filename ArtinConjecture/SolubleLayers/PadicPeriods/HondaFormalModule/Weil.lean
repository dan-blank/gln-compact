import ArtinConjecture.SolubleLayers.PadicPeriods.HondaFormalModule.CartierDuality
import ForMathlib.Compatibility.ShortNames
import ArtinConjecture.SolubleLayers.PadicPeriods.HondaFormalModule.Logarithm
noncomputable section
namespace ArtinSoluble.P.Honda
open Filter Topology Phase Finset Polynomial
variable {p f : ℕ} [hp : Fact p.Prime] {κ K : Type} [Field κ] [Fintype κ] [CharP κ p] [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
local notation "𝔬" => WittVector p κ

namespace Tower
variable {E : IntegralType p f (WittVector p κ) K} (t : Tower E)

def G (m : ℕ) : Finset E.Pt := univ.image fun b : TruncatedWittVector p m κ => b.out • t.ξ m

variable (hκ : Fintype.card κ = p ^ f)
include hκ

end Tower
end ArtinSoluble.P.Honda
