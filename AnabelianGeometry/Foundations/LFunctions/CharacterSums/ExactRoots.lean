import AnabelianGeometry.Foundations.LFunctions.CharacterSums.RootsModuloLevel
import AnabelianGeometry.Foundations.Curves.AffineCurves.Defs
import AnabelianGeometry.Foundations.LFunctions.LPolynomialDegree.PlaceOrbits

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots CharacterSumRootsModLevel EulerProductAndPowerSums KummerReductionSourceData

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
def IsPlaceValueFunction (X : Cv K) (a : ℕ) (dg : X.I → ℕ) (b : HE.Cl K) (Q : ℕ) (f : X.I → kF (K := K) p) : Prop := ∃ c : kF (K := K) p, c ≠ 0 ∧ ∀ (v : X.I) (w : ValuationSubring (HE.Cl K))
  (b₀ : kF (K := K) p), w.comap (algebraMap X.F _) = v.1 → w.valuation (b - (b₀ : HE.Cl K)) < 1 → f v = c ^ dg v * b₀ ^ ((p ^ (a * dg v) - 1) / (Q - 1))
def Ser (X Y : Cv K) (a : ℕ) (bX bY : HE.Cl K) (Q : ℕ) : Prop := X.IsAdmissibleCurve p a ∧ Y.IsAdmissibleCurve p a ∧ ∃ E i₁ dX gX dY gY fX fY D, Eis p E ∧ AreDegreesAndFrobeniusElements p X a dX gX ∧ AreDegreesAndFrobeniusElements p Y a dY gY ∧
  IsPlaceValueFunction p X a dX bX Q fX ∧ IsPlaceValueFunction p Y a dY bY Q fY ∧ EulerProductSeries dX (tc p E ∘ fX) = EulerProductSeries dY (tc p E ∘ fY) * D ∧ ∀ n, ((p : RamifiedWittVector p E (kF (K := K) p)) ^ a) ^ (n - i₁) ∣ PowerSeries.coeff n D
def ForallFunctionFieldWithPlaces (P : ∀ (p : ℕ) [Fact p.Prime] (k L : Type) [Field k] [Field L] [Algebra k L] (_ : Set (ValuationSubring L)), Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (k L : Type)
  [Field k] [Finite k] [CharP k p] [Field L] [Algebra k L], B.IsFunField k L → ∀ S : Set (ValuationSubring L), S.Finite → (∃ v ∈ S, v ≠ ⊤) → P p k L S
def Fx : Prop := ForallFunctionFieldWithPlaces fun p _ k _ _ _ _ S => ∀ om : TeichmullerMapData k p, IsAdditiveModMaximalIdeal om → ∀ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, (∀ x, x ^ Nat.card k = x → σ x = x) →
  ∀ Q m b, σ (sm k om S Q m b) = sm k om S Q m b
end AffineCurveCorrespondences
end G
end PadicSections
