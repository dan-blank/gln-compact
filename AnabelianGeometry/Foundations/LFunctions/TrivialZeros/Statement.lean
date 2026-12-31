import AnabelianGeometry.Foundations.LFunctions.TrivialZeros.CoordinateModPowers
import AnabelianGeometry.Foundations.Statements.GraphsOfMaps.TwoRoots
import AnabelianGeometry.Foundations.Statements.Places.Basic

noncomputable section

namespace PadicSections
namespace G
namespace TrivialZeroRoots

open B HR AffineCurveCorrespondences EulerProductAndPowerSums FunctionFieldLFunctionRoots Polynomial Classical

section
variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p] (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (θ : kF (K := K) p →*₀ EllAdicAlgClosure l)
abbrev CurveMatrixRep (Y : Cv K) (r : ℕ) : Type := Y.G →* Matrix.GeneralLinearGroup (Fin r) (EllAdicAlgClosure l)
def IsFrobeniusAtGoodPlace (Y : Cv K) (w : ValuationSubring (HE.Cl K)) (g : Y.G) (n : ℕ) : Prop := Gd Y.F Y.S w ∧ HE.Fr p g.1 w n
def rv (w : ValuationSubring (HE.Cl K)) (x : HE.Cl K) : kF (K := K) p := Classical.epsilon fun c : kF (K := K) p => w.valuation (x - (c : HE.Cl K)) < 1
def CoeffsCongruentModElement (π : EllAdicAlgClosure l) (P Q : (EllAdicAlgClosure l)[X]) : Prop := ∀ i, 𝒪.valuation (P.coeff i - Q.coeff i) ≤ 𝒪.valuation π
def HasSingleUnitRoot (Y : Cv K) {r : ℕ} (W : CurveMatrixRep l Y r) (la : ValuationSubring (HE.Cl K) → Y.G → ℕ → kF (K := K) p) : Prop := Rp p l Y W ∧ ∃ π : EllAdicAlgClosure l, 𝒪.valuation π < 1 ∧
  ∀ w g n, IsFrobeniusAtGoodPlace p Y w g n → CoeffsCongruentModElement l 𝒪 π (X * (W g).val.charpoly) (X ^ r * (X - C (θ (la w g n))))
def IsRootIndicatorSet (Y : Cv K) (y : HE.Cl K) (E : Finset (kF (K := K) p)) : Prop := ∃ (r : ℕ) (W : CurveMatrixRep l Y r), HasSingleUnitRoot p l 𝒪 θ Y W fun w _ _ => if rv p w y ∈ E then 0 else 1
def Pre (Y : Cv K) (y : HE.Cl K) (E : Finset (kF (K := K) p)) : Prop := ∃ (r a M : ℕ) (W : CurveMatrixRep l Y r) (π : EllAdicAlgClosure l), Rp p l Y W ∧ 1 ≤ M ∧ 𝒪.valuation π < 1 ∧
  ∀ w g n, IsFrobeniusAtGoodPlace p Y w g n → ∃ a', a' ≤ a ∧ a' ≤ r ∧ (a' < a ↔ rv p w y ∈ E) ∧ CoeffsCongruentModElement l 𝒪 π (W g ^ M).val.charpoly (X ^ (r - a') * (X - 1) ^ a')
def MemRootIndicatorSet (y : HE.Cl K) (z : kF (K := K) p) : Prop := ∃ (a : ℕ) (Y : Cv K) (E : Finset (kF (K := K) p)), Y.IsAdmissibleCurve p a ∧ IsTripodCoordinate p Y a y ∧ z ∈ E ∧ IsRootIndicatorSet p l 𝒪 θ Y y E
def vl {n : ℕ} (w : ValuationSubring (HE.Cl K)) (a : Fin n → HE.Cl K) (c : HE.Cl K) (e : Fin n → ℤ) (z : kF (K := K) p) : kF (K := K) p := rv p w c * ∏ i, (z - rv p w (a i)) ^ e i
end
def ForAllValuationCharacterData (P : ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (_ : ValuationSubring (EllAdicAlgClosure l)) (_ : kF (K := K) p →*₀ EllAdicAlgClosure l), Prop) : Prop :=
  ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ 𝒪 r₀ θ, IsPlaceWithTeichmullerSection p l 𝒪 r₀ θ → IsArchimedeanValuation 𝒪 → P p l K 𝒪 θ
def Top : Prop := ForAllValuationCharacterData fun p l _ _ K _ _ 𝒪 θ => ∀ (Y : Cv K) y E, FiniteDimensional K Y.F → Pre p l 𝒪 Y y E → IsRootIndicatorSet p l 𝒪 θ Y y E
def Ind : Prop := ForAllValuationCharacterData fun p l _ _ K _ _ 𝒪 θ => ∀ (Y Y' : Cv K) (a b : ℕ) (s : HE.Cl K) E, Y.IsAdmissibleCurve p a → IsTripodCoordinate p Y a (s ^ l ^ b) → l ^ b ∣ p ^ a - 1 → IsTowerLayer₃ p l Y Y' a →
  Y'.F.toSubfield = SubfieldWithFiniteConstants p {s} a → IsRootIndicatorSet p l 𝒪 θ Y' s E → Pre p l 𝒪 Y (s ^ l ^ b) (E.image (· ^ l ^ b))
def All : Prop := ForAllValuationCharacterData fun p l _ _ K _ _ 𝒪 θ => ∀ (Y : Cv K) a y z, Y.IsAdmissibleCurve p a → IsTripodCoordinate p Y a y → MemRootIndicatorSet p l 𝒪 θ y z
end TrivialZeroRoots
end G
end PadicSections
