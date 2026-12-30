module
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.FieldTheory.TranscendentalSeparable
public import Mathlib.RingTheory.WittVector.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.Perfect

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

section Jets

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] (σ : Type)

variable {σ}

def reduction (F : MvPolynomial σ (WittVector p k)) : MvPolynomial σ k :=
  map (WittVector.constantCoeff : WittVector p k →+* k) F

end Jets


section Module

variable (p : ℕ) [Fact p.Prime] (k : Type) {K σ κ : Type} [Field k] [Field K] [Algebra k K]

def valueAt (ξ : σ → K) (F : MvPolynomial σ (WittVector p k)) : K :=
  aeval ξ (reduction p k F)

variable [Fintype σ]

end Module

end AbcNumberFields.ThetaHeights
