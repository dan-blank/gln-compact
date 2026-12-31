import AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Defs

namespace AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def FreeOrbitSumBound : Prop :=
  ∀ (G X : Type) [Group G] [Finite G] [MulAction G X] [Fintype X] (f : X → ℂ_[p]) (R : ℝ),
    0 ≤ R → (∀ (g : G) (x : X), f (g • x) = f x) → (∀ x, ‖f x‖ ≤ R) →
    (∀ x, f x ≠ 0 → MulAction.stabilizer G x = ⊥) →
    ‖∑ x, f x‖ ≤ R * ‖((Nat.card G : ℕ) : ℚ_[p])‖

def StabiliserOrbitSumBound : Prop :=
  ∀ (G X : Type) [Group G] [Finite G] [MulAction G X] [Fintype X] (f : X → ℂ_[p]) (R : ℝ)
    (e : ℕ), 0 ≤ R → (∀ (g : G) (x : X), f (g • x) = f x) → (∀ x, ‖f x‖ ≤ R) →
    (∀ x, f x ≠ 0 →
      (p : ℝ) ^ (-(e : ℤ)) ≤ ‖((Nat.card (MulAction.stabilizer G x) : ℕ) : ℚ_[p])‖) →
    ‖∑ x, f x‖ ≤ R * (p : ℝ) ^ e * ‖((Nat.card G : ℕ) : ℚ_[p])‖

end
end AbsoluteGrothendieck.SecondMomentDistributions
