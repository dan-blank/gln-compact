module
public import AbcConjecture.NumberFields.ThetaHeights.Statements.Basic

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights.Ring

open MvPolynomial

variable {g M : ℕ} {ε : Type}

def ThetaRing (g M : ℕ) : Prop :=
  ∃ (η : Type) (_ : Fintype η) (_ : DecidableEq η) (wt : η → ℕ)
    (I : Ideal (MvPolynomial (Characteristic g M ⊕ η) ℤ))
    (W : Frame g M → MvPolynomial (Characteristic g M ⊕ η) ℤ)
    (value : η → Matrix (Fin g) (Fin g) ℂ → ℂ) (c : ℂ), c ≠ 0 ∧ I.IsPrime ∧
    (∀ G ∈ I, ∀ m, weightedHomogeneousComponent (Sum.elim (fun _ => 1) wt) m G ∈ I) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial (Characteristic g M) ℤ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ I) ∧
    (∀ f, (W f).IsWeightedHomogeneous (Sum.elim (fun _ => 1) wt) (frameDegree g)) ∧
    (∀ G, G ∈ I ↔ ∀ τ, Siegel τ →
      aeval (Sum.elim (fun a => thetaConstant M τ a) fun y => value y τ) G = 0) ∧
    (∀ τ, Siegel τ → ∀ f,
      aeval (Sum.elim (fun a => thetaConstant M τ a) fun y => value y τ) (W f) =
        c * frameJacobian M τ f) ∧
    IsIntegrallyClosed
      (MvPolynomial (Characteristic g M ⊕ η) ℚ ⧸ Ideal.map (map (Int.castRingHom ℚ)) I)

end AbcNumberFields.ThetaHeights.Ring
