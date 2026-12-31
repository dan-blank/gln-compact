import AnabelianGeometry.Foundations.Curves.AffineCurves.Defs
import AnabelianGeometry.Foundations.Statements.Tripod.Hypotheses
import AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.Defs

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p]
def W4 : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (E : Polynomial ℤ) (a : ℕ), Eis p E → 1 ≤ a → IsDomain (RamifiedWittVector p E (kF (K := K) p)) ∧
  (∃ (O : Type) (_ : CommRing O) (π : O) (h : O →+* RamifiedWittVector p E (kF (K := K) p)), Function.Injective h ∧ h π = pw p E _ ∧ (∀ x, x ∈ h.range ↔ fr p E _ a x = x) ∧
    (Ideal.span {π}).IsMaximal ∧ Finite (O ⧸ Ideal.span {π}) ∧ IsAdicComplete (Ideal.span {π}) O) ∧
  (∀ τ δ : RamifiedWittVector p E (kF (K := K) p), IsUnit τ → pw p E _ ∣ δ → ∃! u, IsUnit u ∧ u ^ 2 - τ * u + δ = 0) ∧
  ∀ (x : RamifiedWittVector p E (HE.Cl K)) (n : ℕ), IsOpen {g : HE.GK K | pw p E _ ^ n ∣ x - WittDigitGaloisAction p E g x}
abbrev ConstantFieldCompositum₄ (X : Cv K) : Subfield (HE.Cl K) := Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p)
def IsUnitRootKummerElement (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (r₀ : 𝒪 →+* kF (K := K) p) (X : Cv K) (a : ℕ) (t : HE.GK K → EllAdicAlgClosure l) (α : HE.Cl K) : Prop := 1 ≤ a ∧ α ≠ 0 ∧ α ^ (p ^ a - 1) ∈ SubfieldWithFiniteConstants p (X.F : Set (HE.Cl K)) a ∧
  {v : ValuationSubring X.F | ∃ w g n, w.comap (algebraMap X.F (HE.Cl K)) = v ∧ Gd X.F X.S w ∧ g ∈ X.G ∧ HE.Fr p g w n ∧ 𝒪.valuation (t g) ≠ 1}.Finite ∧
  ∀ w g (n : ℕ) (x : 𝒪), Gd X.F X.S w → g ∈ X.G → HE.Fr p g w (a * n) → (x : EllAdicAlgClosure l) = t g → IsUnit x → ((r₀ x : kF (K := K) p) : HE.Cl K) * g α = α
def IsConstantFieldExtension₃ (X : Cv K) (a : ℕ) (X' : Cv K) : Prop := X'.F.toSubfield = SubfieldWithFiniteConstants p (X.F : Set (HE.Cl K)) a ∧ X'.IsAdmissibleCurve p a ∧ ∀ w, Gd X'.F X'.S w ↔ Gd X.F X.S w
def ForallWittCurveData (P : ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (_ : 𝒪 →+* kF (K := K) p) (E : Polynomial ℤ)
    (_ : EllAdicAlgClosure l → RamifiedWittVector p E (kF (K := K) p)) (_ : Cv K) (_ : ℕ) (s : ℕ) (_ _ : Fin s → HE.GK K → EllAdicAlgClosure l), Prop) : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ =>
  ∀ (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (r₀ : 𝒪 →+* kF (K := K) p) E a₁ Fd em (X : Cv K) a s (t d : Fin s → HE.GK K → EllAdicAlgClosure l), IsLocalHom r₀ → X.IsAdmissibleCurve p a →
    OutM p l E a₁ X.F X.S (fun i g => t i g.1) (fun i g => d i g.1) 𝒪 r₀ Fd em → (∀ i w g g' n n', Gd X.F X.S w → g ∈ X.G → g' ∈ X.G → HE.Fr p g w n →
      HE.Fr p g' w n' → 𝒪.valuation (t i g) = 1 → 𝒪.valuation (t i g') = 1) →
    (∀ i, ∃ w g n, Gd X.F X.S w ∧ g ∈ X.G ∧ HE.Fr p g w n ∧ 𝒪.valuation (t i g) = 1) → P p l K 𝒪 r₀ E em X a s t d
def IsUnitRootCharacter (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (E : Polynomial ℤ) (em : EllAdicAlgClosure l → RamifiedWittVector p E (kF (K := K) p)) (X : Cv K) (t d : HE.GK K → EllAdicAlgClosure l) (U : X.G →* (RamifiedWittVector p E (kF (K := K) p))ˣ) : Prop :=
  (∀ n : ℕ, IsOpen {g : X.G | pw p E (kF (K := K) p) ^ n ∣ ((U g : (RamifiedWittVector p E (kF (K := K) p))ˣ) : RamifiedWittVector p E (kF (K := K) p)) - 1}) ∧ ∀ w (g : X.G) (n : ℕ), Gd X.F X.S w → HE.Fr p g.1 w n → 𝒪.valuation (t g.1) = 1 →
    ((U g : (RamifiedWittVector p E (kF (K := K) p))ˣ) : RamifiedWittVector p E (kF (K := K) p)) ^ 2 - em (t g.1) * ((U g : (RamifiedWittVector p E (kF (K := K) p))ˣ) : RamifiedWittVector p E (kF (K := K) p)) + em (d g.1) = 0
def LC : Prop := ForallWittCurveData fun p l _ _ K _ _ 𝒪 r₀ E em X a _ t d => ∀ i₁ i₂ U₁ U₂ a' α₁ α₂ w (N : ℕ), IsUnitRootCharacter p l 𝒪 E em X (t i₁) (d i₁) U₁ →
  IsUnitRootCharacter p l 𝒪 E em X (t i₂) (d i₂) U₂ → (∀ g, fr p E (kF (K := K) p) a ((U₁ g : (RamifiedWittVector p E (kF (K := K) p))ˣ) : RamifiedWittVector p E (kF (K := K) p)) = U₁ g ∧ fr p E (kF (K := K) p) a ((U₂ g : (RamifiedWittVector p E (kF (K := K) p))ˣ) : RamifiedWittVector p E (kF (K := K) p)) = U₂ g) → IsUnitRootKummerElement p l 𝒪 r₀ X a' (t i₁) α₁ → IsUnitRootKummerElement p l 𝒪 r₀ X a' (t i₂) α₂ →
  (∀ w' (g : X.G) (n : ℕ), Gd X.F X.S w' → HE.Fr p g.1 w' n → fr p E (kF (K := K) p) 1 (em (d i₁ g.1)) = em (d i₂ g.1)) → Gd X.F X.S w →
  (∃ g ∈ X.G, ∃ n, HE.Fr p g w n ∧ (𝒪.valuation (t i₁ g) ≠ 1 ∨ 𝒪.valuation (t i₂ g) ≠ 1)) → 1 ≤ N →
  (∀ g : X.G, HE.InertAt g.1 w → fr p E (kF (K := K) p) 1 ((U₁ g : (RamifiedWittVector p E (kF (K := K) p))ˣ) : RamifiedWittVector p E (kF (K := K) p)) ^ N = ((U₂ g : (RamifiedWittVector p E (kF (K := K) p))ˣ) : RamifiedWittVector p E (kF (K := K) p)) ^ N) → (α₁ ^ p / α₂) ^ 2 ∈ ConstantFieldCompositum₄ p X
end AffineCurveCorrespondences
end G
end PadicSections
