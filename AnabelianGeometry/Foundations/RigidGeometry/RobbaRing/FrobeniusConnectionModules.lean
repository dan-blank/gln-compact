import AnabelianGeometry.Foundations.Statements.Tripod.Hypotheses

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusConnectionModule

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots AffineCurveCorrespondences

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p] (E : Polynomial ℤ) (a : ℕ) {A : FrobeniusPsiRing} (ι : A.Γ →+* RamifiedWittVector p E (HE.Cl K))
structure FrobeniusConnection (A : FrobeniusPsiRing) where
  j : ℕ
  Φ : A.M
  N : A.M
def FrobeniusConnection.IsHorizontal₂ (d : A.Γ →+ A.Γ) (o : FrobeniusConnection A) : Prop := A.π ^ o.j • o.Φ.map d + o.N * o.Φ = ((A.Q : A.Γ) * A.y ^ (A.Q - 1)) • (o.Φ * o.N.map A.φ)
def FrobeniusConnection.IsDefinedOverLocalization (o : FrobeniusConnection A) (R : Set A.Γ) : Prop := ∃ (Ψ : A.M) (k : ℕ), o.Φ * Ψ = A.π ^ k • (1 : A.M) ∧ ∀ u v, o.Φ u v ∈ R ∧ o.N u v ∈ R ∧ Ψ u v ∈ R
def FrobeniusConnection.IsChangeOfBasis (d : A.Γ →+ A.Γ) (o o' : FrobeniusConnection A) (P : A.M) : Prop := P.det ≠ 0 ∧ A.π ^ o'.j • (o.Φ * P.map A.φ) = A.π ^ o.j • (P * o'.Φ) ∧
  A.π ^ o'.j • (A.π ^ o.j • P.map d + o.N * P) = A.π ^ o.j • (P * o'.N)
def WittCochainLevelCondition {H : Subgroup (HE.GK K)} (j : ℕ) (F₁ : IntermediateField K (HE.Cl K)) (Φ : A.M) (w : ValuationSubring (HE.Cl K)) (τ δ : H → RamifiedWittVector p E (kF (K := K) p)) : Prop :=
  ∃ Φw : Matrix (Fin 2) (Fin 2) (RamifiedWittVector p E w), Φw.map (wm p E w.subtype) = Φ.map ι ∧ ∀ rs : w →+* kF (K := K) p, (∀ x : w, w.valuation ((x : HE.Cl K) - (rs x : HE.Cl K)) < 1) →
    ∀ (g : H) (n : ℕ), g.1 ∈ F₁.fixingSubgroup → HE.Fr p g.1 w (a * n) →
      (((List.range n).map fun i => Φw.map ((fr p E _ (a * i)).comp (wm p E rs))).prod).trace = pw p E _ ^ (j * n) * τ g ∧
      (((List.range n).map fun i => Φw.map ((fr p E _ (a * i)).comp (wm p E rs))).prod).det = pw p E _ ^ (2 * j * n) * δ g
def OverconvergentSpan (y : HE.Cl K) (Y : Finset (kF (K := K) p)) {r : ℕ} (m : Fin r → A.Γ) : Set A.Γ := {x | ∃ (C : ℕ) (β : Fin r → A.Γ), (∀ t, IsOverconvergentRational p E a ι y Y C (β t)) ∧ x = ∑ t, β t * m t}
def Iso {H : Subgroup (HE.GK K)} (F₁ : IntermediateField K (HE.Cl K)) (S₁ : Set (ValuationSubring F₁)) (y : HE.Cl K) (Y : Finset (kF (K := K) p)) {r : ℕ} (m : Fin r → A.Γ)
    (d : A.Γ →+ A.Γ) (τ δ : H → RamifiedWittVector p E (kF (K := K) p)) (o : FrobeniusConnection A) : Prop := o.IsHorizontal₂ d ∧ o.IsDefinedOverLocalization (OverconvergentSpan p E a ι y Y m) ∧ (∀ w, Off p y Y w → WittCochainLevelCondition p E a ι o.j F₁ o.Φ w τ δ) ∧
  ∀ w, Gd F₁ S₁ w → ∃ o' P, o.IsChangeOfBasis d o' P ∧ o'.IsDefinedOverLocalization (DigitsInValuationSubring p E ι w) ∧ WittCochainLevelCondition p E a ι o'.j F₁ o'.Φ w τ δ
end FrobeniusConnectionModule
end G
end PadicSections
