import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part05
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CappedLevelSteps
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.EdgeGroupDefs

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.CuspidalExtension Module AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
section
variable (p : ℕ) [Fact p.Prime] {K Ω Q E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] (𝓘 : Set (Set Q)) (j : Q →* E) (π : E →* (Ω ≃ₐ[K] Ω))
def LayerCohomologyPowerIsMotivic : Prop := ∀ (O : OpenSubgroup Q) (N : Subgroup E) (Δ : Subgroup N) [Δ.Normal] (H : Submodule ℂ_[p] (O → ℂ_[p])) (ϖ : N ⧸ Δ → Ω → Ω) (η : N ⧸ Δ →* End ℂ_[p] H),
  (∀ e, e ∈ N ↔ ∀ x : O, ∃ y : O, j y = e * j x * e⁻¹) → (∀ e, e ∈ Δ ↔ ∃ x : O, j x = e.1) → (H : Set (O → ℂ_[p])) = AbsoluteGenusZero.PadicComplexHoms p {x : O | x.1 ∈ ⋃₀ 𝓘} → (∀ e : N, ϖ e = π e) →
  (∀ (e : N) (l : H) (x y : O), j y = e * j x * e.1⁻¹ → (η e l).1 y = l.1 x) → H ≠ ⊥ → ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra Ω Ω') (_ : IsAlgClosed Ω') (r : ℕ) (C : Fin r → IntermediateField Ω Ω')
    (ε : _) (d : ℕ) (T : Fin d → H →ₗ[ℂ_[p]] AbsoluteGenusZero.CurveHomProduct p C), AbsoluteGenusZero.IsCurveMotiveRealization C ϖ η ⊥ ε (Set.range T) ∧ Function.Injective fun v : Fin d → H => ∑ i, T i (v i)
variable {p} in
def PairsOverPlace (ι : Ω →+* PadicAlgCl p) : Set (E × padicAbsGaloisGroup p) := {z | ∀ y, ι (π z.1 y) = z.2 (ι y)}
variable {p}
def CuspGroups₄ {g n : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p g n Q) : Set (Set Q) := insert {1} {H | ∃ i q, H = Set.range fun t => q * S.c i t * q⁻¹}
end
def ForallMarkedExtensions (T : ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (K Ω P E : Type) [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E], Mx (cy p K Ω) g n P E → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (K Ω P E : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
    (X : Mx (cy p K Ω) g (n + 1) P E), p ≠ 2 → 2 ≤ 2 * g + n → T p g (n + 1) K Ω P E X
end ProPGrothendieck.MotivicMarkedExtensions
