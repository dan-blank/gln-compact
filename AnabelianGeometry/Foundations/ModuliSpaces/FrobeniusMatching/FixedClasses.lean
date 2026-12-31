import AnabelianGeometry.Foundations.ModuliSpaces.FrobeniusMatching.MonomialMatrix
import AnabelianGeometry.Foundations.ModuliSpaces.TowerGroups.Unipotence
import AnabelianGeometry.Foundations.ModuliSpaces.DefinableFamilies.LevelKernel
import AnabelianGeometry.Foundations.ModuliSpaces.LabelledCurves.RigidRange
import AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms
import AnabelianGeometry.Foundations.Families.CurveModels.PrincipalDivisorFamilies

namespace PadicSections
namespace G
namespace FrobeniusMatchingMonomialMatrix
open B HR LabelledCurveModuli FixedPointSeriesCongruence
noncomputable section
variable {k k' : Type} [Field k] [Field k'] {n l : ℕ}
def cw (X : Cu k n) (τ : TestDatum l n) (ζ : k) (φ : X.A ≃+* X.A) (𝒜 : Set (Fin τ.r → HPlace k X.L)) (e : ZMod (l ^ τ.b)) : ℕ :=
  {O : Set (MarkedCoverData₂ X τ) | ∃ m ∈ HurwitzSet X τ ζ, m.1 ∈ 𝒜 ∧ O = Set.range (fun h => hs X τ h m) ∧
    ∃ h, IsMarkedCoverTransport X τ φ m (hs X τ h m) ∧ τ.ch h = Multiplicative.ofAdd e}.ncard
def RootTuples (X : Cu k n) (f : X.L) {r : ℕ} (c : Fin r → k) : Set (Fin r → HPlace k X.L) :=
  {P | ∏ a, (Polynomial.X - Polynomial.C (valAt (P a) f)) = Polynomial.X ^ r + ∑ a, Polynomial.C (c a) * Polynomial.X ^ (a : ℕ)}
def B1 : Prop := ∀ p l g n : ℕ, p.Prime → l.Prime → p ≠ l → ∀ (k k₁ : Type) [Field k] [Field k₁] [CharP k p] [Countable k₁], PadicSections.V.IsAlgebraicOverFiniteField k →
  ∀ (τ : TestDatum l (n + 1)) (X : ℕ → Cu k (n + 1)) (φ : ∀ i, (X i).A ≃+* (X i).A) (d : ℕ → ℕ) (x : ∀ i, ℕ → (X i).L) (y : ℕ → CanonicalBasisIndex g n → k) (ζ : ℕ → k) (c : ℕ → Fin τ.r → k),
  (∀ i, InRigidRange g (X i) ∧ (X i).IsFrobeniusOfExponent₂ (p ^ d i) (φ i) ∧ (X i).IsCanonicalBasis g (x i) (y i) ∧ IsPrimitiveRoot (ζ i) (l ^ τ.b)) →
  ∀ (U : Ultrafilter ℕ) (J : k₁ →+* UltralimitFunctionField.UP U fun _ => k) (X₁ : Cu k₁ (n + 1)) (x₁ : ℕ → X₁.L) (y₁ : CanonicalBasisIndex g n → k₁) (ζ₁ : k₁) (c₁ : Fin τ.r → k₁), (U : Filter ℕ) ≤ Filter.cofinite →
  InRigidRange g X₁ → X₁.IsCanonicalBasis g x₁ y₁ → (∀ a, J (y₁ a) = UltralimitFunctionField.mk U fun i => y i a) → J ζ₁ = UltralimitFunctionField.mk U ζ → (∀ a, J (c₁ a) = UltralimitFunctionField.mk U fun i => c i a) →
  ∀ (z : k₁ ≃+* k₁) ψ, X₁.FixesLabelledPlacesOver ψ z → z ζ₁ = ζ₁ → (∀ a, z (c₁ a) = c₁ a) → (∀ a (f : ℕ → k), J a = UltralimitFunctionField.mk U f → J (z a) = UltralimitFunctionField.mk U fun i => f i ^ p ^ d i) →
  ∀ e, ∀ᶠ i in (U : Filter ℕ), cw (X i) τ (ζ i) (φ i) (RootTuples _ (x i (2 * g + 1)) (c i)) e = cw X₁ τ ζ₁ ψ (RootTuples _ (x₁ (2 * g + 1)) c₁) e

end
end FrobeniusMatchingMonomialMatrix
end G
end PadicSections
