import Mathlib
import ZilberPink.ModularEffective.Defs
import ZilberPink.Modular.AxSchanuel.Rank
import ZilberPink.Modular.Reduction.Main
import ZilberPink.Tori.Lemmas
import ZilberPink.EllipticPowers.Defs
import ZilberPink.Modular.Reduction.Arcs
import ZilberPink.ModularEffective.Relations.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularEffective.C

open ZilberPinkModularCurves ZilberPinkModular ModularCurvesEffective MvPolynomial
open ZilberPinkTori (td)

noncomputable section

def WeakZilberPinkData : Prop :=
  ∀ (n δ : ℕ) (K k : IntermediateField ℚ ℂ) (x : Fin n → ℂ)
    (J T1 I : Finset (Fin n)), K ≤ k → Pos k x J T1 I → 2 ≤ δ →
    ∃ (δ1 : ℕ) (C : IntermediateField ℚ ℂ) (D : Derivation C ℂ ℂ) (t P Q R : Fin n → ℂ)
      (w : Option (Fin n) → ℂ) (a : Fin n → Option (Fin n)) (ξ : Fin n → ℂ),
      δ1 ≤ δ ^ ex n ∧ (∀ z, z ∈ C ↔ D z = 0) ∧ IsAlgClosed C ∧ (∀ c : K, (c : ℂ) ∈ C) ∧
      IsBoundedDeformation K δ1 δ ξ x ∧ ξ = jInvariantOfEisenstein Q R ∧ (∀ i, i ∉ J → D (t i) ≠ 0) ∧ (∀ i, Q i ^ 3 ≠ R i ^ 2) ∧
      (∀ i, D (P i) = D (t i) * (P i ^ 2 - Q i) ∧ D (Q i) = D (t i) * (4 * (P i * Q i - R i)) ∧
        D (R i) = D (t i) * (6 * (P i * R i - Q i ^ 2))) ∧
      (∀ i, i ∈ J → ξ i ∈ C) ∧
      ∀ i, i ∉ J → (∀ b, a i = some b → b ∈ T1 \ I) ∧ t i ∈ IntermediateField.adjoin C {w (a i)}

end

end ModularEffective.C
