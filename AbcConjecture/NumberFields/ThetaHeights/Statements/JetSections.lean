module
public import AbcConjecture.NumberFields.ThetaHeights.Statements.Basic
public import AbcConjecture.Foundations.WittJets.WittPolynomials.Defs
public import AbcConjecture.Foundations.JetTheory.BandUniqueness

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField Height Module

structure Cone where
  θ : Type
  η : Type
  Φ : Type
  A : Type
  [fθ : Fintype θ]
  [fη : Fintype η]
  [fΦ : Fintype Φ]
  [fA : Fintype A]
  [dθ : DecidableEq θ]
  [dη : DecidableEq η]
  wt : η → ℕ
  I : Ideal (MvPolynomial (θ ⊕ η) ℤ)
  graded : ∀ G ∈ I, ∀ m, weightedHomogeneousComponent (Sum.elim (fun _ => 1) wt) m G ∈ I
  integral : ∀ y, ∃ q : Polynomial (MvPolynomial θ ℤ), q.Monic ∧
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ I
  k₁ : ℕ
  W : Φ → MvPolynomial (θ ⊕ η) ℤ
  W_homogeneous : ∀ f, (W f).IsWeightedHomogeneous (Sum.elim (fun _ => 1) wt) k₁
  bound : A → Finset (θ ⊕ η)
  eqn : ∀ α, bound α → MvPolynomial (θ ⊕ η) ℤ
  eqn_mem : ∀ α i, eqn α i ∈ I
  Δ : A → MvPolynomial (θ ⊕ η) ℤ
  Δ_homogeneous : ∀ α, ∃ m, (Δ α).IsWeightedHomogeneous (Sum.elim (fun _ => 1) wt) m
  minor_dvd : ∀ α, (Matrix.of fun i j : bound α => pderiv (j : θ ⊕ η) (eqn α i)).det ∣ Δ α
  span : ∀ α, ∀ G ∈ I, Δ α * G ∈ Ideal.span (Set.range (eqn α))

attribute [instance] Cone.fθ Cone.fη Cone.fΦ Cone.fA Cone.dθ Cone.dη

namespace Cone

variable (𝒞 : Cone)

def weight : 𝒞.θ ⊕ 𝒞.η → ℕ := Sum.elim (fun _ => 1) 𝒞.wt

def thetaPoint {g M : ℕ} (eθ : 𝒞.θ ≃ Characteristic g M) (value : 𝒞.η → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : 𝒞.θ ⊕ 𝒞.η → ℂ :=
  Sum.elim (fun a => thetaConstant M τ (eθ a)) value

end Cone

end AbcNumberFields.ThetaHeights
