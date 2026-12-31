import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.PBasisExpansion.Statement

noncomputable section

open Classical

namespace PadicSections.G.PBasisExpansionReduction

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def Tr : Prop :=
  ∀ (p : ℕ) (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω], p.Prime → CharP Ω p →
  ∀ (F E : IntermediateField K Ω), F ≤ E → (∀ c ∈ E, IsSeparable F c) →
  ∀ (ι : Type) [Fintype ι] (b : ι → Ω), (∀ i, b i ∈ F) →
  (∀ y ∈ F, ∃ a : ι → Ω, (∀ i, a i ∈ F) ∧ y = ∑ i, a i ^ p * b i) →
  (∀ a : ι → Ω, (∀ i, a i ∈ F) → ∑ i, a i ^ p * b i = 0 → ∀ i, a i = 0) →
  (∀ y ∈ E, ∃ a : ι → Ω, (∀ i, a i ∈ E) ∧ y = ∑ i, a i ^ p * b i) ∧
  (∀ a : ι → Ω, (∀ i, a i ∈ E) → ∑ i, a i ^ p * b i = 0 → ∀ i, a i = 0)

end PadicSections.G.PBasisExpansionReduction
