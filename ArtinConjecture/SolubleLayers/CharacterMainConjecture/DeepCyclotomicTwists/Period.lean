import ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.TwistedMeans
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.AlmostOrthonormalBases
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Periods.ExponentialComparison
noncomputable section
namespace ArtinSoluble.C.Deep
open Filter Topology IsUltrametricDist PadicHodge.G
open PadicHodge hiding io
open scoped Nat
variable {p : ℕ} [hp : Fact p.Prime] {k c c' : ℕ} {x y t : BdRPlus p} {r r' : ℝ}
open Rec.ReciprocityPeriods (U U_mul U_mono pow_mem_U aD_mem_U_zero)

def Bd (k c : ℕ) : AddSubgroup (BdRPlus p) := (U k 0).comap (.mulLeft ((p : BdRPlus p) ^ c))

theorem theta_fD_eq_toCp (a : Qp p) : thD p (fD p a) = P.toPadicComplex₂ a := thetaBdR_algClosureToBdRPlus a

def ex {R : Type} [CommRing R] (ι : Qp p →+* R) (t : R) (k : ℕ) (a : Qp p) : R := ∑ i ∈ .range k, ι (a ^ i / i !) * t ^ i

structure IsFontaineElement (t : BdRPlus p) : Prop where
  assoc : Associated (xiBdRPlus p) t
  σ : ∀ g, σDp g t = fD p (epsL g) * t
  root : ∀ {ζ l}, ζ ^ p ^ l = 1 → ∃ a : ℚ, IsRoot ζ a ∧ ∀ k, fD p ζ * ex (fD p) t (k + 1) a ∈ Bd (k + 1) 0

end ArtinSoluble.C.Deep
