module
public import AbcConjecture.NumberFields.Vojta.WeakDiscriminant.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Slow
open NumberField Height Module AbcVojtaHyperbolicity MvPolynomial

structure Frames (P : Pair) : Type 1 where
  B : Type
  [fintype : Fintype B]
  u : B → Fin P.n → P.K
  ne_zero : ∀ β i, u β i ≠ 0
  jac_ne_zero : ∀ β, P.logJacobian (u β) ≠ 0

attribute [instance] Frames.fintype

def scale (P : Pair) {F : Type} [Field F] [NumberField F] (z : Point P.K F) : ℝ :=
  logHeight (fun i => z.val (P.x i)) / finrank ℚ F

def OnFamily {γ σ L : Type} [CommRing L] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (h : MvPolynomial (γ ⊕ σ) ℤ)
    (c : γ → L) (v : σ → L) : Prop :=
  (∀ f ∈ I, aeval (Sum.elim c v) f = 0) ∧ aeval (Sum.elim c v) h ≠ 0

def FibreDimLT {γ σ : Type} (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (h : MvPolynomial (γ ⊕ σ) ℤ) (s : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (c : γ → L) (v : σ → L), OnFamily I h c v →
    ∀ T : Fin s → σ, ¬ AlgebraicIndependent (IntermediateField.adjoin ℚ (Set.range c)) (v ∘ T)

def Dominates {γ σ K : Type} [CommRing K] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (e : σ → K) : Prop :=
  ∀ f : MvPolynomial σ ℤ, rename Sum.inr f ∈ I ↔ aeval e f = 0

namespace Frames
variable {P : Pair} (𝒰 : Frames P)

abbrev Index : Type := Fin (P.M + 1) ⊕ (𝒰.B × Fin P.n) ⊕ 𝒰.B

def gen : 𝒰.Index → P.K := Sum.elim P.x (Sum.elim (fun q => 𝒰.u q.1 q.2) fun β => P.logJacobian (𝒰.u β))

end Frames

def FrameSumLe : Prop := ∀ (F B τ : Type) [Field F] [NumberField F] [Fintype B] (j : B → F) (u : B → τ → F)
  (a : InfinitePlace F → B) (b : FinitePlace F → B), frameSum j u a b ≤ ∑ β, logHeight₁ (j β)

end AbcNumberFields.V.Slow
