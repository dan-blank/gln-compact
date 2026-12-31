import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.Part01

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Topology Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X X' : ClosedCurveField p} (A : CurveWithCusps X) (A' : CurveWithCusps X') (d : SheetWithZero 2 X)
def PreservesSmallness (K : Subgroup (padicAbsGaloisGroup p)) : Prop := K.Normal ∧ IsClosed (K : Set (padicAbsGaloisGroup p)) ∧ ∀ B, HasFewCyclicDegreePExtensions B → IsClosed (B : Set (padicAbsGaloisGroup p)) → HasFewCyclicDegreePExtensions (B ⊓ K)
end
def LieTypeGroupsAndPowers : Prop := ForallOddPrimes fun p _ => PreservesSmallness (padicInertiaSubgroup p) ∧ (∀ K K' : Subgroup (padicAbsGaloisGroup p), PreservesSmallness K → PreservesSmallness K' → PreservesSmallness (K ⊓ K')) ∧ ∀ (U : OpenSubgroup (padicAbsGaloisGroup p)) k (π : U →* GL (Fin k) ℤ_[p]), Continuous π → PreservesSmallness (π.ker.map U.toSubgroup.subtype).normalCore ∧
  ∀ (B H : Subgroup U) t, IsClosed (B : Set U) → IsClosed (H : Set U) → H.relIndex (π.ker ⊓ B) ≠ 0 → (∀ γ ∈ B, γ ^ p ^ t ∈ H) → H.relIndex B ≠ 0
end ProPGrothendieck.CurvesOverTowers
