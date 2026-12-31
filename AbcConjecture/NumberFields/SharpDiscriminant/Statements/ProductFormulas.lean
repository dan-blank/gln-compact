module
public import AbcConjecture.NumberFields.Foundations.NumberFieldDefs

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.SharpDiscriminant.Core
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField IsDedekindDomain

abbrev FinitePrime₂ (L : Type) [Field L] [NumberField L] := HeightOneSpectrum (𝓞 L)
section
variable {L : Type} [Field L] [NumberField L]
def Over (w : FinitePrime₂ L) (q : ℕ) : Prop := q.Prime ∧ (q : 𝓞 L) ∈ w.asIdeal
end

def evB {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) : MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim (fun g => (c g : S)) x)
def evP {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S :=
  a.eval₂ (evB c x) Θ
def Eqn {p : ℕ} {S : Type} (n : ℕ) (a b : WittVector p S) : Prop := ∀ j < n, a.coeff j = b.coeff j
structure Model (γ : Type) (s : ℕ) (Φ B : Type) where
  dl : MvPolynomial (γ ⊕ Fin s) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  el : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  mp : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  inv : Φ → Φ
  fr : B → Fin s → Φ
  root : B
  par : B → B
  rk : B → ℕ
  pos : B → Fin s
  P : B → MvPolynomial (γ ⊕ Option (Fin s)) ℤ
  u : B → Φ
  u' : B → Φ
  ph : B → Φ
  monic : W.Monic ∧ ∀ f, (mp f).Monic
  rk_le : ∀ β, rk β ≤ s
  rk_root : rk root = 0
  step : ∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i
namespace Model
variable {γ Φ B : Type} {s : ℕ} (𝓜 : Model γ s Φ B) (c : γ → ℤ)
def arg {S : Type} (v : Φ → S) (β : B) : Option (Fin s) → S := fun o => o.elim (v (𝓜.fr (𝓜.par β) (𝓜.pos β))) fun i => v (𝓜.fr β i)
variable {L : Type} [Field L] [NumberField L]
def val (t : Fin s → ℚ) (ϑ : L) (f : Φ) : L :=
  evP c (fun i => (t i : L)) ϑ (𝓜.el f) / evB c (fun i => (t i : L)) 𝓜.dl
open Classical in
def eps (t : Fin s → ℚ) (ϑ : L) (w : FinitePrime₂ L) (β : B) : ℝ := if ∀ i, w.valuation L (𝓜.val c t ϑ (𝓜.fr β i)) = 1 then 0 else 1
end Model
end AbcNumberFields.SharpDiscriminant.Core
