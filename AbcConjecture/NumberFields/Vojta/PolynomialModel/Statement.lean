module
public import AbcConjecture.NumberFields.Vojta.WeakDiscriminant.ProductFormulas

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.FrameModel
open MvPolynomial
open AbcNumberFields.SharpDiscriminant.Core (Model)

def relations {γ K : Type} [CommRing K] (c : γ → K) : Ideal (MvPolynomial γ ℤ) :=
  RingHom.ker (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K)

def allValues {γ ι Φ S : Type} (c : γ → S) (x : ι → S) (Θ : S) (v : Φ → S) : (γ ⊕ ι) ⊕ Option Φ → S :=
  Sum.elim (Sum.elim c x) fun o => o.elim Θ v

def IsMinimal {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K) (ϑ : K)
    (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : Prop :=
  ∀ a, a.degree < W.degree → evalRoot c x ϑ a = 0 → ∀ k, evalAt c x (a.coeff k) = 0

def FreeCoordinates : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (γ ι : Type) (c : γ → K)
  (x : ι → K), (∀ g, c g ∈ κ) → AlgebraicIndependent κ x → ∀ (S : Type) [CommRing S] (c' : γ → S) (x' : ι → S),
    Satisfies (relations c) c' → ∀ f, evalAt c x f = 0 → evalAt c' x' f = 0

def CoverSpecialises : Prop := ∀ (K S γ ι Φ : Type) [CommRing K] [CommRing S] (dl : MvPolynomial (γ ⊕ ι) ℤ)
  (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (c : γ → K) (x : ι → K)
  (ϑ : K) (v : Φ → K) (c' : γ → S) (x' : ι → S) (Θ : S) (v' : Φ → S), W.Monic → IsMinimal c x ϑ W →
  evalRoot c x ϑ W = 0 → (∀ f, evalAt c x dl * v f = evalRoot c x ϑ (el f)) →
  (∀ f, evalAt c x f = 0 → evalAt c' x' f = 0) → IsUnit (evalAt c' x' dl) → evalRoot c' x' Θ W = 0 →
  (∀ f, evalAt c' x' dl * v' f = evalRoot c' x' Θ (el f)) →
    Satisfies (relations (allValues c x ϑ v)) (allValues c' x' Θ v')

end AbcNumberFields.V.FrameModel
