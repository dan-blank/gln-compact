import ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.TwistedMeans
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Periods.ExponentialComparison
noncomputable section
namespace ArtinSoluble.C.Deep
open Filter Topology IsUltrametricDist PadicHodge.G
open PadicHodge hiding io
open scoped Nat
variable {p : ℕ} [hp : Fact p.Prime] {k c c' : ℕ} {x y t : BdRPlus p} {r r' : ℝ}
open Rec.ReciprocityPeriods (U U_mul U_mono pow_mem_U aD_mem_U_zero)

def Bd (k c : ℕ) : AddSubgroup (BdRPlus p) := (U k 0).comap (.mulLeft ((p : BdRPlus p) ^ c))

def ex {R : Type} [CommRing R] (ι : Qp p →+* R) (t : R) (k : ℕ) (a : Qp p) : R := ∑ i ∈ .range k, ι (a ^ i / i !) * t ^ i

end ArtinSoluble.C.Deep
