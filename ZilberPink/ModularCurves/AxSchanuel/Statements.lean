import Mathlib
import ZilberPink.ModularCurves.Defs
import ZilberPink.ModularCurves.LocalBranches.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.I

open Metric
open scoped MatrixGroups

noncomputable section

def HcN (n : ℕ) : Set (Fin n → ℂ) := Set.univ.pi fun _ => UpperHalfPlaneSet₅

def arcOf {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : Piece n) : ℂ → Fin n → ℂ :=
  fun u => act γ (P.β u)

def IsArc {n : ℕ} (C : Curve n) (α : ℂ → Fin n → ℂ) : Prop :=
  ∃ (γ : Fin n → SL(2, ℤ)) (P : Piece n), Over P C ∧ α = arcOf γ P

def Good {n : ℕ} (α0 : Piece n) (α : ℂ → Fin n → ℂ) : Prop :=
  ∀ F : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ F (HcN n) →
    ((∀ u ∈ UpperHalfPlaneSet₅, F (α u) = 0) ↔ ∀ u ∈ UpperHalfPlaneSet₅, F (α0.β u) = 0)

def InGamma {n : ℕ} (α0 : Piece n) (γ : Fin n → SL(2, ℤ)) : Prop :=
  ∀ α : ℂ → Fin n → ℂ, Good α0 α → Good α0 (fun u => act γ (α u))

structure Setup (n : ℕ) where
  C : Curve n
  α0 : Piece n
  S0 : Finset (Fin n)
  hover : Over α0 C
  S0_ne : S0.Nonempty
  S0_sub : S0 ⊆ C.S

def I1a : Prop :=
  ∀ (n : ℕ) (C : Curve n) (α0 : Piece n) (α α' : ℂ → Fin n → ℂ), IsArc C α → IsArc C α' →
    ¬ (α '' UpperHalfPlaneSet₅ ∩ α' '' UpperHalfPlaneSet₅).Countable → (Good α0 α ↔ Good α0 α')

def I1c : Prop :=
  ∀ (n : ℕ) (C : Curve n) (α0 : Piece n) (α : ℂ → Fin n → ℂ), C.S.Nonempty → IsArc C α →
    Good α0 α → ∀ (ι : Type) [Countable ι] (A : ι → ℂ → Fin n → ℂ), (∀ m, IsArc C (A m)) →
      ∀ (W : Set (Fin n → ℂ)) (O : Set ℂ) (pick : ℂ → ι), W.Countable → O ⊆ UpperHalfPlaneSet₅ →
        (∀ u ∈ O, α u ∉ W → ∃ v ∈ UpperHalfPlaneSet₅, A (pick u) v = α u) →
          {u | u ∈ O ∧ (α u ∈ W ∨ ¬ Good α0 (A (pick u)))}.Countable

def I1d : Prop :=
  ∀ (n : ℕ) (α0 : Piece n) (γ : Fin n → SL(2, ℤ)) (α : ℂ → Fin n → ℂ),
    Good α0 α → Good α0 (fun u => act γ (α u)) → InGamma α0 γ

def I1e : Prop :=
  ∀ (n : ℕ) (α0 : Piece n) (γ : Fin n → SL(2, ℤ)) (P : Piece n),
    Good α0 (arcOf γ P) →
      Good α0 (arcOf (fun k => γ k * ModularGroup.T ^ (P.e k : ℤ)) P)

def I2 : Prop :=
  ∀ (n : ℕ) (X : Setup n) (i : Fin n), i ∈ X.C.S →
    UpperHalfPlaneSet₅ ⊆ closure (⋃ (α : ℂ → Fin n → ℂ) (_ : IsArc X.C α ∧ Good X.α0 α), (fun u => α u i) '' UpperHalfPlaneSet₅)

def br (p r : Fin 3 → ℚ) : Fin 3 → ℚ :=
  ![p 0 * r 1 - p 1 * r 0, 2 * (p 0 * r 2 - p 2 * r 0), p 1 * r 2 - p 2 * r 1]

def vecPoly {σ : Type} (p : Fin 3 → ℚ) (k : σ) : MvPolynomial σ ℂ :=
  MvPolynomial.C (p 0 : ℂ) + MvPolynomial.C (p 1 : ℂ) * MvPolynomial.X k +
    MvPolynomial.C (p 2 : ℂ) * MvPolynomial.X k ^ 2

def der {σ : Type} (ξ : σ → Fin 3 → ℚ) :
    Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ) :=
  MvPolynomial.mkDerivation ℂ fun k => vecPoly (ξ k) k

def brT {σ : Type} (ξ ξ' : σ → Fin 3 → ℚ) : σ → Fin 3 → ℚ := fun k => br (ξ k) (ξ' k)

def Iα {n : ℕ} (α0 : Piece n) (S0 : Finset (Fin n)) : Set (MvPolynomial S0 ℂ) :=
  {Q | ∀ u ∈ UpperHalfPlaneSet₅, MvPolynomial.eval (fun k : S0 => α0.β u k) Q = 0}

def gLie {n : ℕ} (α0 : Piece n) (S0 : Finset (Fin n)) : Set (S0 → Fin 3 → ℚ) :=
  {ξ | ∀ Q ∈ Iα α0 S0, der ξ Q ∈ Iα α0 S0}

def sq (a c : ℚ) : Fin 3 → ℚ := ![a ^ 2, -2 * a * c, c ^ 2]

def xiArc {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : Piece n) (S0 : Finset (Fin n)) :
    S0 → Fin 3 → ℚ :=
  fun k => (P.e k : ℚ) • sq (γ k 0 0 : ℚ) (γ k 1 0 : ℚ)

def I3a : Prop :=
  ∀ (σ : Type) (ξ ξ' : σ → Fin 3 → ℚ), der (brT ξ ξ') = ⁅der ξ, der ξ'⁆

def I3b : Prop :=
  ∀ (n : ℕ) (α0 : Piece n) (S0 : Finset (Fin n)),
    0 ∈ gLie α0 S0 ∧ (∀ ξ ∈ gLie α0 S0, ∀ ξ' ∈ gLie α0 S0, ξ + ξ' ∈ gLie α0 S0) ∧
      (∀ q : ℚ, ∀ ξ ∈ gLie α0 S0, q • ξ ∈ gLie α0 S0) ∧
        ∀ ξ ∈ gLie α0 S0, ∀ ξ' ∈ gLie α0 S0, brT ξ ξ' ∈ gLie α0 S0

def I3c : Prop :=
  ∀ (n : ℕ) (X : Setup n) (γ : Fin n → SL(2, ℤ)) (P : Piece n), Over P X.C →
    Good X.α0 (arcOf γ P) → xiArc γ P X.S0 ∈ gLie X.α0 X.S0

def I3d : Prop :=
  ∀ (n : ℕ) (X : Setup n) (i : Fin n) (hi : i ∈ X.S0),
    (∃ (γ : Fin n → SL(2, ℤ)) (P : Piece n), Over P X.C ∧ Good X.α0 (arcOf γ P) ∧
      ∃ e : ℚ, 0 < e ∧ xiArc γ P X.S0 ⟨i, hi⟩ = ![e, 0, 0]) ∧
    (∃ (γ : Fin n → SL(2, ℤ)) (P : Piece n), Over P X.C ∧ Good X.α0 (arcOf γ P) ∧
      ∃ e : ℚ, 0 < e ∧ xiArc γ P X.S0 ⟨i, hi⟩ = ![0, 0, e])

def ProjectionSurjective {n : ℕ} (X : Setup n) : Prop :=
  ∀ (i : Fin n) (hi : i ∈ X.S0) (p : Fin 3 → ℚ), ∃ ξ ∈ gLie X.α0 X.S0, ξ ⟨i, hi⟩ = p

def I4b : Prop :=
  ∀ (n : ℕ) (X : Setup n), ProjectionSurjective X →
    (∀ (i : Fin n) (hi : i ∈ X.S0) (k : Fin n) (hk : k ∈ X.S0), i ≠ k →
      ∃ ξ ∈ gLie X.α0 X.S0, ξ ⟨i, hi⟩ = 0 ∧ ξ ⟨k, hk⟩ ≠ 0) →
    Indep X.α0 X.S0

def I4c : Prop :=
  ∀ (n : ℕ) (X : Setup n), ProjectionSurjective X →
    ∀ (i : Fin n) (hi : i ∈ X.S0) (k : Fin n) (hk : k ∈ X.S0), i ≠ k →
      (∀ ξ ∈ gLie X.α0 X.S0, ξ ⟨i, hi⟩ = 0 → ξ ⟨k, hk⟩ = 0) →
        ∃ θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ), (∀ p r, θ (br p r) = br (θ p) (θ r)) ∧
          ∀ ξ ∈ gLie X.α0 X.S0, ξ ⟨k, hk⟩ = θ (ξ ⟨i, hi⟩)

def mulLin (a c a' c' : ℚ) : Fin 3 → ℚ := ![a * a', -(a * c' + c * a'), c * c']

def thetaC (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (p : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun j => ∑ m : Fin 3, p m * ((θ (Pi.single m 1) j : ℚ) : ℂ)

def evalQuadratic (p : Fin 3 → ℂ) (w : ℂ) : ℂ := p 0 + p 1 * w + p 2 * w ^ 2

def Psi (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (z w : ℂ) : ℂ :=
  evalQuadratic (thetaC θ ![z ^ 2, -2 * z, 1]) w

def DeltaC (z : ℂ) : ℂ := ModularForm.discriminant (UpperHalfPlane.ofComplex z)

def Phi (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (z w : ℂ) : ℂ := Psi θ z w ^ 6 * DeltaC z * DeltaC w

def push (g : SL(2, ℤ)) (p : Fin 3 → ℚ) : Fin 3 → ℚ :=
  ![p 0 * (g 0 0 : ℚ) ^ 2 - p 1 * (g 0 0 : ℚ) * (g 0 1 : ℚ) + p 2 * (g 0 1 : ℚ) ^ 2,
    -2 * p 0 * (g 0 0 : ℚ) * (g 1 0 : ℚ) + p 1 * ((g 0 0 : ℚ) * (g 1 1 : ℚ) + (g 0 1 : ℚ) * (g 1 0 : ℚ))
      - 2 * p 2 * (g 0 1 : ℚ) * (g 1 1 : ℚ),
    p 0 * (g 1 0 : ℚ) ^ 2 - p 1 * (g 1 0 : ℚ) * (g 1 1 : ℚ) + p 2 * (g 1 1 : ℚ) ^ 2]

def I5a : Prop :=
  ∀ (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (lam mu a c a' c' : ℚ),
    (∀ p r, θ (br p r) = br (θ p) (θ r)) → 0 < lam → 0 < mu →
      θ ![1, 0, 0] = lam • sq a c → θ ![0, 0, 1] = mu • sq a' c' →
        lam * mu * (c * a' - a * c') ^ 2 = 1 ∧
          θ ![0, 1, 0] = (c * a' - a * c')⁻¹ • mulLin a c a' c'

def I5b : Prop :=
  ∀ (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (lam mu a c a' c' : ℚ),
    (∀ p r, θ (br p r) = br (θ p) (θ r)) → 0 < lam → 0 < mu →
      θ ![1, 0, 0] = lam • sq a c → θ ![0, 0, 1] = mu • sq a' c' →
        ∀ z w : ℂ, Psi θ z w =
          (lam : ℂ) * (((a' : ℂ) - (c' : ℂ) * w) / (((lam * (c * a' - a * c') : ℚ)) : ℂ) -
            z * ((a : ℂ) - (c : ℂ) * w)) ^ 2

def I5d : Prop :=
  ∀ (n : ℕ) (X : Setup n) (i : Fin n) (hi : i ∈ X.S0) (k : Fin n) (hk : k ∈ X.S0), i ≠ k →
    ∀ θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ), (∀ p r, θ (br p r) = br (θ p) (θ r)) →
      (∀ ξ ∈ gLie X.α0 X.S0, ξ ⟨k, hk⟩ = θ (ξ ⟨i, hi⟩)) →
        ∀ γ : Fin n → SL(2, ℤ), InGamma X.α0 γ →
          ∀ p : Fin 3 → ℚ, θ (push (γ i) p) = push (γ k) (θ p)

def I5e : Prop :=
  ∀ (θ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) (g h : SL(2, ℤ)),
    (∀ p, θ (push g p) = push h (θ p)) →
      ∀ z ∈ UpperHalfPlaneSet₅, ∀ w ∈ UpperHalfPlaneSet₅, Phi θ (moebiusActionComplex g z) (moebiusActionComplex h w) = Phi θ z w

def I6 : Prop :=
  ∀ (n : ℕ) (X : Setup n) (i : Fin n) (hi : i ∈ X.S0) (k : Fin n) (hk : k ∈ X.S0), i ≠ k →
    ∀ θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ), (∀ p r, θ (br p r) = br (θ p) (θ r)) →
      (∀ ξ ∈ gLie X.α0 X.S0, ξ ⟨k, hk⟩ = θ (ξ ⟨i, hi⟩)) →
        ∀ u ∈ UpperHalfPlaneSet₅, Phi θ (X.α0.β u i) (X.α0.β u k) = 0

def AxSchanuelForPieces : Prop :=
  ∀ (n : ℕ) (C : Curve n) (α0 : Piece n) (S0 : Finset (Fin n)), Over α0 C → S0.Nonempty →
    S0 ⊆ C.S →
      Indep α0 S0 ∨ ∃ i ∈ S0, ∃ k ∈ S0, i ≠ k ∧
        ∃ g : Matrix (Fin 2) (Fin 2) ℤ, ∀ u ∈ UpperHalfPlaneSet₅, MobiusRel g (α0.β u k) (α0.β u i)

theorem mobius_eq_coe_smul (g : SL(2, ℤ)) (τ : UpperHalfPlane) :
    moebiusActionComplex g (τ : ℂ) = ((g • τ : UpperHalfPlane) : ℂ) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [moebiusActionComplex]

theorem good_self {n : ℕ} (α0 : Piece n) : Good α0 α0.β := fun _ _ => Iff.rfl

theorem arcOf_one {n : ℕ} (P : Piece n) : arcOf 1 P = P.β := by
  funext u k
  simp [arcOf, act, moebiusActionComplex]

theorem isArc_self {n : ℕ} (C : Curve n) (P : Piece n) (h : Over P C) : IsArc C P.β :=
  ⟨1, P, h, (arcOf_one P).symm⟩

end

end ZilberPinkModularCurves.I
