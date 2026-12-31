import Mathlib
import AnabelianGeometry.Foundations.ModuliSpaces.DefinableFamilies.LevelKernel

noncomputable section

namespace PadicSections
namespace G
namespace FixedPointSeriesCongruence
open HR Function Classical LabelledCurveModuli B

def ForAllValidFamilies (P : ∀ (Φ : Fa) (_ : CA Φ), Prop) : Prop := ∀ Φ : Fa, Φ.IsValidFamily → ∀ c : CA Φ, c.Spec → P Φ c
def H0 : Prop := ForAllValidFamilies fun Φ c => c.amb.IsValidAmbient ∧ (∀ τ i (m m' : Φ.Fm τ i), Set.range (c.pt m) = Set.range (c.pt m') → ∃! h, m' = c.sm h m) ∧
  ∀ r j : ℕ, ∃ (ι : Type) (_ : Finite ι) (τ : ι → Φ.TestDatumType), (∀ ν, (τ ν).1.2 = j ∧ (τ ν).1.1.r = r) ∧
    ∀ i (D : Set (Φ.UnlabelledPlace i)), D.encard = r → ∃! ν, ∃ m : Φ.Fm (τ ν) i, Set.range (c.pt m) = D
def H1 : Prop := ForAllValidFamilies fun Φ c => ∀ S : Sp c.amb, S.IsValidSpace → ∀ w : ∀ i, Φ.FrobeniusExponentPair i → S.Y i → ZMod (Φ.l ^ Φ.b), IsCodeCocycleWeight S w →
  ∃ (ι : Type) (_ : Fintype ι) (τ : ι → TestDatum Φ.l (Φ.n + 1)), (∀ ν, (τ ν).b = Φ.b) ∧ ∀ i (ξ : Φ.FrobeniusExponentPair i),
    {y | S.fr ξ y = y}.ncard = ∑ ν, cnt (Φ.X i) (τ ν) (Φ.ζ i) ξ.1.1 ∧ ∀ ω : Φ.k, ω ^ Φ.l ^ Φ.b = 1 → ∃ z : ι → PowerSeries Φ.k,
      (∀ ν, IsHurwitzOrbitEulerProduct (Φ.X i) (τ ν) (Φ.ζ i) ω ξ.1.1 (z ν)) ∧ weightedOrbitZeta (S.fr ξ) (fun y => ω ^ (w i ξ y).val) = ∏ ν, z ν
end FixedPointSeriesCongruence
end G
end PadicSections
