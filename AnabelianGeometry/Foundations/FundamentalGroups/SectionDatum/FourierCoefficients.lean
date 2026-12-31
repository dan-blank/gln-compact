import Mathlib
import AnabelianGeometry.Foundations.Statements.SenTheory.Defs
import AnabelianGeometry.Foundations.Statements.SenTheory.SenOperatorFamily
import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.CyclotomicField
import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.UltrametricLemma
import Mathlib
noncomputable section
open Classical
namespace PadicSections.G.SectionFourierCoefficients
open PadicSections.G.SectionDatumSenTheory
variable {l : ℕ} [Fact l.Prime]
def up (E : PruferCharEmbedding l) {r : ℕ} (V : PruferNode l r → ℂ_[l]) (T : Fin r → ℂ_[l]) : ℂ_[l] := V fun j => Function.invFun E.1 (T j)
def Fit (E : PruferCharEmbedding l) (E' : CyclotomicNodeFunctions.Cy l ℂ_[l]) : Prop := ∀ (m x : ℕ) (y : PruferGroup l), x < l ^ m →
  (E.1 y = E'.ε m ^ x ↔ fr y = x / (l : ℝ) ^ m) ∧ ∃ y' : PruferGroup l, E.1 y' = E'.ε m ^ x
def RealizesAction (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (φ : Au l → PruferNode l 2 → ℂ_[l]) (𝒜 : CyclotomicNodeFunctions.Act l ℂ_[l]) : Prop := ∃ ι : 𝒜.G → Au l,
  (∀ g, IsIsometryFixingField k (ι g) ∧ (∀ z, 𝒜.σ g z = ι g z) ∧ 𝒜.ψ g = up E (φ (ι g))) ∧ ∀ σ, IsIsometryFixingField k σ → ∃ g, ι g = σ
def Br : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l), (∃ E', Fit E E') ∧
  (∀ (r m : ℕ) (K : ℝ) (V : PruferNode l r → ℂ_[l]), Lam E m K V ↔ CyclotomicNodeFunctions.IsBoundedPolynomialOnRoots (l ^ m) (up E V) K) ∧
  (∀ E' V, Fit E E' → IsOrderOneVanishingOnSimplex E V → CyclotomicNodeFunctions.IsOrderOneVanishingBelowLine E' (up E V)) ∧
  ∀ k φ, (∀ σ, IsIsometryFixingField k σ → Bd E 1 (φ σ)) → ∃ 𝒜, RealizesAction E k φ 𝒜
end PadicSections.G.SectionFourierCoefficients
