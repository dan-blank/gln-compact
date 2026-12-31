import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part08
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part07
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DescentSteps

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
open Filter IntermediateField Module
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {K κ Ω Q E : Type} [Field K] [Field κ] [Algebra K κ] [Field Ω] [Algebra (Qb p) Ω] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E] {M : IntermediateField (Qb p) Ω}
  (𝓘 : Set (Set Q)) (h : Ge M →* Q) (j : Q →* E) (π : E →* (κ ≃ₐ[K] κ))
variable (p) in
def CompletedCyclicLayersMotivic : Prop := ∀ (O : OpenSubgroup Q) (ψ : O →* ℂ_[p]) (Γ : Subgroup E) (H : Submodule ℂ_[p] (ψ.ker → ℂ_[p])) (η : Γ →* End ℂ_[p] H), IsLocallyConstant ψ → (∀ e, e ∈ Γ ↔ ∀ x : O, ∃ y : O, j y = e * j x * e⁻¹ ∧ ψ y = ψ x) →
  (∀ l, l ∈ H ↔ l ∈ AbsoluteGenusZero.PadicComplexHoms p {x : ψ.ker | x.1.1 ∈ ⋃₀ 𝓘} ∧ ∀ (d : O) x, l (MulAut.conjNormal d x) = ψ d * l x) → (∀ (e : Γ) (l : H) (x y : ψ.ker), j y.1 = e.1 * j x.1 * e.1⁻¹ → (η e l).1 y = l.1 x) → H ≠ ⊥ →
  Algebra.adjoin ℂ_[p] (Set.range η) = ⊤ → AbsoluteGenusZero.IsCutOutOfCurves (fun e : Γ => π e) η (Subfield.closure (Set.range ψ))
variable {h}
def LayerWithFilledCusps.NontrivialAtCuspsWithTails (l : LayerWithFilledCusps h) (T : Finset Ω) (O : Subgroup l.P) (ψ : O →* ℂ_[p]) : Prop := (∀ V, IsPlaceTrivialOnConstants (Qb p) V → AbsoluteGenusZero.InertiaImage l.k V = {1} ∨ ∃ y : O, y.1 ∈ AbsoluteGenusZero.InertiaImage l.k V ∧ ψ y ≠ 1) ∧
  ∃ (d : Ge l.L) (o : l.k d ∈ O) (m s : ℕ) (y : Fin (s + 2) → O) (C : IntermediateField (Qb p) Ω), IsPrimitiveRoot (ψ ⟨_, o⟩) (p ^ (m + 1)) ∧ ψ ^ p ^ (m + 1) = 1 ∧ IsFreeProPOn₂ p y ∧ (∀ z, z ∈ C ↔ ∀ u, l.k u ∈ ψ.ker.map O.subtype → u.1 z = z) ∧
    CurveTowers.M.HasConjugateTails {γ | (∀ z ∈ T, γ z = z) ∧ (∀ c : ℚ_[p], γ (algebraMap (Qb p) Ω (algebraMap _ _ c)) = algebraMap (Qb p) Ω (algebraMap _ _ c)) ∧ ActsByRelation l.k γ (· = ·)} C d.1.toRingEquiv m (s + 1)
def LayerWithFilledCusps.LevelOrbitCondition (l : LayerWithFilledCusps h) (T : Finset Ω) : Prop := ∀ S, FirstTwoGenerateQuotient l.x S → ∃ O ≤ S.toOpenSubgroup, ContainsCharacterBall p (l.NontrivialAtCuspsWithTails T O.toSubgroup)
end
end ProPGrothendieck.CurveTowers.A
