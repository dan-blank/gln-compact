import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Statement
namespace AbsoluteGrothendieck.MagnusFoxCusps
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def MarkedGroupHypotheses (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    (ρ : H0 →* MulAut V) {g m : ℕ} (α β : Fin g → V) (x : Fin (m + 1) → V)
    (e : Multiplicative ℤ_[p] →* V) : Prop :=
  p ≠ 2 ∧ IsOpen (H0 : Set (padicInertiaSubgroup p)) ∧ ProP p V ∧ MarkSys p α β x ∧ isJointlyContinuousAction p H0 V ρ ∧
    Marked p ρ x ∧ Continuous e ∧ e (Multiplicative.ofAdd 1) = x (Fin.last m) ∧
    (∀ σ : H0, ρ σ (x (Fin.last m)) = e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p)))) ∧
    homSpannedByWeightsZeroOne p H0 V ρ ∧ TwistN p H0 V ρ x (g + m)

def DepthAll {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    (ρ : H0 →* MulAut F) : Prop :=
  ∀ V : Subgroup F, IsOpen (V : Set F) → ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧
    H ≤ H0 ∧ actionPreservesSubgroup p ρ H V ∧ ∀ f : V → ℂ_[p], vanishesOnAugmentationCube p f →
      ∃ (n : ℕ) (c : Fin n → ℂ_[p]) (ψ : Fin n → V → ℂ_[p]) (k : Fin n → ℤ),
        (∀ i, vanishesOnAugmentationCube p (ψ i) ∧ ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ (v : V) (h : ρ σ (v : F) ∈ V),
          ψ i ⟨ρ σ (v : F), h⟩ = cyclotomicCharPow p (σ : padicInertiaSubgroup p) (k i) * ((σ : padicInertiaSubgroup p) • ψ i v)) ∧
        f = fun v => ∑ i, c i * ψ i v

def AtCusp {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    (ρ : H0 →* MulAut F) (z : F) : Prop :=
  ∃ e : Multiplicative ℤ_[p] →* F, Continuous e ∧ e (Multiplicative.ofAdd 1) = z ∧
    ∀ σ : H0, ρ σ z = e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p)))

end
end AbsoluteGrothendieck.MagnusFoxCusps
