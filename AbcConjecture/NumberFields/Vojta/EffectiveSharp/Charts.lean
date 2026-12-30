module
public import AbcConjecture.NumberFields.Vojta.Effective.GenericPoint.Statement
public import AbcConjecture.NumberFields.Vojta.SharpDiscriminant.Cartan.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.EffSharp
open AbcVojtaHyperbolicity NumberField MvPolynomial Module Matrix AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.EffectiveHeightInequalities.Field AbcNumberFields.V.Sharp
open AbcNumberFields.V.Sharp.Cartan (place)
open Fintype (card)

def IsLocal {K F : Type} [Field K] [Field F] (z : Point K F) : Prop := ∀ f ∈ z.A, z.val f ≠ 0 → f⁻¹ ∈ z.A

structure Chart : Type 1 extends Fibration where
  γ : Type
  ι : Type
  [fintypeγ : Fintype γ]
  [fintypeι : Fintype ι]
  c : γ → K
  w : ι → K
  m : ℕ
  j : Fin m → γ
  z : Point K ℚ
  isLocal : IsLocal z
  mem : (∀ k, c k ∈ z.A) ∧ (∀ l, w l ∈ z.A) ∧ ∀ i, T i ∈ z.A

attribute [instance] Chart.fintypeγ Chart.fintypeι

def bound (Λ : ℝ) (w : Option Nat.Primes) : ℝ := w.elim (Real.exp Λ) fun _ => 1

namespace Chart
variable (X : Chart)

def y : Fin X.m ⊕ Fin X.s → X.K := Sum.elim (X.c ∘ X.j) X.T

def Size (g : ℕ) : Prop := Sized g X.toFibration X.y X.c X.w

def row {κ : Type} (v : κ → Derivation ℚ X.K X.K) (f : X.K) : κ → ℚ := fun a => X.z.val (v a f / f)

structure Extension (X X' : Chart) where
  j : X.K →+* X'.K
  e : Fin X.s ↪ Fin X'.s
  coord : ∀ i, X'.T (e i) = j (X.T i)
  const : ∀ x ∈ X.κ, j x ∈ X'.κ
  size : ∀ g x, AlgOfSize g X.y x → AlgOfSize g X'.y (j x)
  val : ∀ x ∈ X.z.A, j x ∈ X'.z.A ∧ X'.z.val (j x) = X.z.val x

end Chart

variable (G G' : ℕ → ℕ)

end AbcNumberFields.V.EffSharp
