import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CappedLevelSteps

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceActionLimitTower NumberField Module
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
section
variable {p : ℕ} [Fact p.Prime] {K Ω Ω' Γ : Type} [Field K] [Field Ω] [Algebra K Ω] [Field Ω'] [Algebra Ω Ω'] [Group Γ] [TopologicalSpace Γ] {r : ℕ}
def IsFrobeniusPower₃ (N : ℕ) (g : Ω ≃ₐ[K] Ω) : Prop := ∃ (w : Ideal (𝓞 Ω)) (q : ℕ), w.IsMaximal ∧ (N : 𝓞 Ω) ∉ w ∧ 1 < q ∧ ∀ x, g • x - x ^ q ∈ w
def IsSmoothCurveAction₂ (C : Fin r → IntermediateField Ω Ω') (π : Γ → Ω → Ω) (ρ : Γ →* End ℂ_[p] (CurveHomProduct p C)) : Prop := ∃ (σ : Γ →* Equiv.Perm (Fin r)) (a : Γ → Fin r → RingAut Ω'),
  (∀ i, Cv (C i) ∅ ∧ ∀ z ∈ C i, IsOpen {e | σ e i = i ∧ a e i z = z} ∧ ∀ e e', a (e' * e) i z = a e' (σ e i) (a e i z)) ∧ ∀ e, IsCurvePermutingAction C (π e) (σ e) (a e) (ρ e)
variable {P E : Type} [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] (X : Mx (cy p K Ω) 0 r P E)
end
def AV (T : ∀ (p : ℕ) [Fact p.Prime] (K Ω Γ V : Type) [Field K] [Field Ω] [Algebra K Ω] [Group Γ] [TopologicalSpace Γ] [AddCommGroup V] [Module ℂ_[p] V],
    (Γ →* Ω ≃ₐ[K] Ω) → (Γ →* End ℂ_[p] V) → Set (End ℂ_[p] V) → Prop) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (K Ω Ω' Γ : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Field Ω'] [Algebra Ω Ω'] [IsAlgClosed Ω'] [Group Γ] [TopologicalSpace Γ] [Pf Γ]
    (r : ℕ) (C : Fin r → IntermediateField Ω Ω') (π : Γ →* Ω ≃ₐ[K] Ω) ρ, Continuous π → IsOpen (π.range : Set (Ω ≃ₐ[K] Ω)) → IsSmoothCurveAction₂ C (π ·) ρ → T p K Ω Γ (CurveHomProduct p C) π ρ (CurveCorrespondenceOperators p C)
variable (p : ℕ) [Fact p.Prime]
def RationalCorrespondenceTraces : Prop := AV (fun p _ _ _ _ V _ _ _ _ _ _ _ π ρ S => ∀ B ∈ S, ∃ N ≠ 0, ∀ e, IsFrobeniusPower₃ N (π e) → ∃ t : ℚ, (ρ e⁻¹ * B).trace ℂ_[p] V = t) p
def SemisimpleAndTateProperty : Prop := AV (fun p _ _ _ _ V _ _ _ _ _ _ _ _ ρ S => (∀ W : Submodule ℂ_[p] V, (∀ e, W.map (ρ e) ≤ W) → ∃ W', (∀ e, W'.map (ρ e) ≤ W') ∧ IsCompl W W') ∧
  ∀ B, (∀ e, Commute B (ρ e)) → B ∈ Submodule.span ℂ_[p] S) p
def CorrespondenceRingSmoothAction : Prop := AV (fun p _ _ _ _ V _ _ _ _ _ _ _ _ ρ S => FiniteDimensional ℂ_[p] V ∧ (∀ B, Continuous fun e => (ρ e * B).trace ℂ_[p] V) ∧ ∀ (Z : Subfield ℂ_[p]), ∀ B ∈ Submodule.span Z S,
  (∀ B' ∈ Submodule.span Z S, B * B' ∈ Submodule.span Z S) ∧ (∀ e, ρ e * B * ρ e⁻¹ ∈ Submodule.span Z S) ∧ IsOpen {e | Commute B (ρ e)}) p
end ProPGrothendieck.AbsoluteGenusZero
