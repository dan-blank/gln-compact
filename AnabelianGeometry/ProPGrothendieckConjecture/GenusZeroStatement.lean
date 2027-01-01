import AnabelianGeometry.ProPGrothendieckConjecture.Statement

noncomputable section
namespace ProPGrothendieck
open IntermediateField
section
variable (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {n : ℕ} (x : Fin n → Q)
def IsProPPuncturedSphereGroup : Prop := 3 ≤ n ∧ (List.ofFn x).prod = 1 ∧ ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ ξ : Fin n → P, (List.ofFn ξ).prod = 1 →
  ∃! t : Q →* P, IsLocallyConstant t ∧ t ∘ x = ξ
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (F : IntermediateField K Ω)
def LiesOverRationalPointOutside (D : Set (ValuationSubring F)) (V : ValuationSubring Ω) : Prop :=
  IsPlaceTrivialOnConstants K V ∧ V.comap (algebraMap F Ω) ∉ D ∧ ∀ f ∈ F, f ∈ V → ∃ c, V.valuation (f - algebraMap K Ω c) < 1
end
end ProPGrothendieck
