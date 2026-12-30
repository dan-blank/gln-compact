module
public import AbcConjecture.NumberFields.Vojta.WeakDiscriminant.ProductFormulas
public import AbcConjecture.NumberFields.SharpDiscriminant.LocalForms.Frames

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Types
open AbcFoundations AbcFoundations.WittJets.WittPolynomials NumberField Module AbcVojtaHyperbolicity Height
open AbcNumberFields.SharpDiscriminant.Core (Model)
open AbcNumberFields.SharpDiscriminant.Forms (FrameAlg)

structure Class (Φ B : Type) (s : ℕ) where
  frame : B
  top : Φ
  side : Bool
  e : Fin s → ℤ
  ε : ℕ
  N : ℕ

abbrev Tower (Φ : Type) (s : ℕ) : Type := Option Φ ⊕ Option (Fin s) ⊕ Fin s

namespace Class
variable {γ Φ B : Type} {s : ℕ} (𝓜 : Model γ s Φ B) (κ : Class Φ B s)

def tower {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : Tower Φ s → S :=
  Sum.elim (fun o => o.elim 1 v * v (𝓜.inv κ.top))
    (Sum.elim (fun o => o.elim (u κ.side : S) fun i => v (𝓜.fr κ.frame i) * (u κ.side ^ (-κ.e i) : Sˣ))
      fun i => v (𝓜.inv (𝓜.fr κ.frame i)) * (u κ.side ^ (κ.e i + κ.ε) : Sˣ))

def gain (l D : ℕ) {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : S :=
  v (𝓜.ph κ.frame) ^ l * v κ.top ^ D * ((u κ.side)⁻¹ ^ κ.N : Sˣ)

def Form (l D : ℕ) (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (JetTheory.Kb p))
    (Q : O (JetTheory.Kb p) fun _ : Fin s => n) (R : O (JetTheory.Kb p) fun _ : Tower Φ s => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (JetTheory.Kb p) S] (T : Pt p (Fin s) S) (Θ : WittVector p S) (v : Pt p Φ S)
    (u : Bool → (WittVector p S)ˣ), let c' := fun g => WittVector.map (algebraMap (JetTheory.Kb p) S) (c g)
    IsUnit (evalAt c' T 𝓜.dl) → evalRoot c' T Θ 𝓜.W = 0 →
    (∀ f, evalAt c' T 𝓜.dl * v f = evalRoot c' T Θ (𝓜.el f)) →
    ev (JetTheory.Kb p) _ T Q =
      (κ.gain 𝓜 l D v u).coeff 0 ^ p ^ (n - 1) * ev (JetTheory.Kb p) _ (κ.tower 𝓜 v u) R
end Class

def LocalSizes : Prop := ∀ (F : Type) [Field F] [NumberField F] (Φ : Type) [Fintype Φ] (v : Φ → F)
  (a : InfinitePlace F → Φ) (b : FinitePlace F → Φ),
  (Function.support fun w : FinitePlace F => Real.posLog (w (v (b w)))).Finite ∧
    ∑ w : InfinitePlace F, w.mult * Real.posLog (w (v (a w))) + ∑ᶠ w : FinitePlace F, Real.posLog (w (v (b w))) ≤
      ∑ f, logHeight₁ (v f)

def FiniteValues : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F),
  2 ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧
    ∀ x : F, x ≠ 0 → ∃ e : ℤ, w x = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ (-e)

def PrimeBelow : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ q : FinitePlace F → ℕ,
  (∀ w, (q w).Prime ∧ q w ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧ w (q w : F) ≤ (q w : ℝ)⁻¹ ∧
    (∀ q' : ℕ, q'.Prime → q' ≠ q w → w (q' : F) = 1) ∧
    (¬ (q w : ℤ) ∣ discr F → w (q w : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹)) ∧
  ∀ (m : ℕ) (S : Finset (FinitePlace F)), m ≠ 0 → ∑ w ∈ S, -Real.log (w (m : F)) ≤ finrank ℚ F * Real.log m

def Uniformiser : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ) (A : ℕ), 0 < A →
  (Function.support n).Finite → (∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : ℕ) (S : Finset (FinitePlace F)), u ≠ 0 ∧ Real.log u ≤ 2 * ∑ᶠ w, n w ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ finrank ℚ F * (2 * (∑ᶠ w, n w) / A + Real.log |(discr F : ℝ)|)

def HeightNat : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ), m ≠ 0 →
  ht (m : F) ≤ Real.log m ∧ ht (m : F)⁻¹ ≤ Real.log m

def UniformiserOf : Prop := PrimeBelow → Uniformiser

end AbcNumberFields.V.Types
