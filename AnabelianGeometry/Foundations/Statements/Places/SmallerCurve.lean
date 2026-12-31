import AnabelianGeometry.Foundations.Statements.KummerTheory.LocalCharacters
import AnabelianGeometry.Foundations.Statements.Tripod.SmallImage
import AnabelianGeometry.Foundations.LFunctions.CharacterSums.RootsModuloLevel
import AnabelianGeometry.Foundations.GaloisRepresentations.TripodFamily.Statement
import AnabelianGeometry.Foundations.GroupTheory.SL2.Action

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p]
def Ext (X X' : Cv K) (a : ℕ) : Prop := X'.F.toSubfield = SubfieldWithFiniteConstants p (X.F : Set (HE.Cl K)) a ∧ ∀ w, Gd X'.F X'.S w → Gd X.F X.S w
def ExponentPolynomial (N f x₁ x₂ : ℕ) : Polynomial (ZMod p) := DigitBinomialProduct p f ((p ^ f - 1) / N * x₁) ((p ^ f - 1) / N * x₂)
def IsPlaceWithTeichmullerSection (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (r₀ : 𝒪 →+* kF (K := K) p) (θ : kF (K := K) p →*₀ EllAdicAlgClosure l) : Prop :=
  IsLocalHom r₀ ∧ ∀ c, ∃ h : θ c ∈ 𝒪, r₀ ⟨θ c, h⟩ = c
variable (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (r₀ : 𝒪 →+* kF (K := K) p) (θ : kF (K := K) p →*₀ EllAdicAlgClosure l) (X Y : Cv K) (C : Subgroup (HE.GK K × HE.GK K))
def Lvl (m b f x₁ x₂ : ℕ) : Prop := 1 ≤ f ∧ l ^ b ∣ p ^ f - 1 ∧ m ∣ p ^ f - 1 ∧ Nat.Coprime m ((p ^ f - 1) / m) ∧ 0 < x₁ ∧ x₁ < l ^ b ∧ 0 < x₂ ∧ x₂ < l ^ b ∧
  ∀ G : Polynomial (ZMod p), G ^ m ≠ ExponentPolynomial p (l ^ b) f x₁ x₂
def IsPartnerModuloPowers (y : HE.Cl K) (m b f x₁ x₂ : ℕ) (u : HE.Cl K) : Prop := ∃ (X' Y' : Cv K) (a c : ℕ) (ρ : Y'.G →* _) (t : HE.GK K → EllAdicAlgClosure l) (α φ : HE.Cl K), f ∣ a ∧
  IsConstantFieldExtension₃ p X a X' ∧ IsConstantFieldExtension₃ p Y a Y' ∧ Rx p l Y' y θ (l ^ b) x₁ x₂ ρ ∧ (∀ g (g' : Y'.G), (g, g'.1) ∈ C → t g = (ρ g').val.trace) ∧ IsUnitRootKummerElement p l 𝒪 r₀ X' a t α ∧
  Nat.Coprime c m ∧ φ ^ m = u ∧ φ ≠ 0 ∧ (α ^ ((p ^ f - 1) / m) * φ) ^ c ∈ ConstantFieldCompositum₄ p X
def IsPowerInSubfield (F : IntermediateField K (HE.Cl K)) (m : ℕ) (u : (HE.Cl K)ˣ) : Prop := ∃ z ∈ F, (u : HE.Cl K) = z ^ m
def ForallPlaceCurvePairData (P : ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (_ : 𝒪 →+* kF (K := K) p)
    (_ : kF (K := K) p →*₀ EllAdicAlgClosure l) (_ _ : Cv K) (_ : Subgroup (HE.GK K × HE.GK K)) (_ : ℕ), Prop) : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ =>
  ∀ 𝒪 r₀ θ (X Y : Cv K) C a, IsPlaceWithTeichmullerSection p l 𝒪 r₀ θ → X.IsAdmissibleCurve p a → Y.IsAdmissibleCurve p a → Cor p l X Y C → P p l K 𝒪 r₀ θ X Y C a
def IsSUnitOnCurve (S : Set (ValuationSubring X.F)) (u : HE.Cl K) : Prop := u ∈ X.F ∧ ∀ w, Gd X.F S w → w.valuation u = 1
def IsUniformFiniteSetAndBound (S : Set (ValuationSubring X.F)) (B : ℕ) : Prop := S.Finite ∧ X.S ⊆ insert ⊤ S ∧ ∀ r e b f x₁ x₂ y, r.Prime → B < r → IsNonconstantExceptionalUnit p Y y → ZerosHavePrimePowerOrder l Y y → Lvl p l (r ^ e) b f x₁ x₂ →
  ∃ u : (HE.Cl K)ˣ, IsSUnitOnCurve X S u ∧ IsPartnerModuloPowers p l 𝒪 r₀ θ X Y C y (r ^ e) b f x₁ x₂ u ∧ ∀ u' : (HE.Cl K)ˣ, (u' : HE.Cl K) ∈ X.F →
    IsPartnerModuloPowers p l 𝒪 r₀ θ X Y C y (r ^ e) b f x₁ x₂ u' → IsPowerInSubfield X.F (r ^ e) (u / u')
def P2 : Prop := ForallPlaceCurvePairData fun p l _ _ _ _ _ 𝒪 r₀ θ X Y C a => ∃ S B, 6 * l * p ^ (2 * a) ≤ B ∧ IsUniformFiniteSetAndBound p l 𝒪 r₀ θ X Y C S B
def KummerCharactersAgreeUpToPower (e : ℕ) (f u : HE.Cl K) (n : ℕ) : Prop := ∀ φ ψ : HE.Cl K, φ ^ l ^ e = f → ψ ^ l ^ e = u → ∀ q ∈ C, q.1 ∈ HE.barPart (K := K) p ⊤ → q.2 φ * ψ ^ n = φ * q.1 ψ ^ n
def cl (W : CharacterSumRootsModLevel.LinePointClassData X.F) (t : Fin W.τ) (i : ℕ) : HE.Cl K := ∏ j, (W.g j : HE.Cl K) ^ (W.s t j (W.l ^ i)).val
end AffineCurveCorrespondences
end G
end PadicSections

end
