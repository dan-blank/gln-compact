import Mathlib
import AnabelianGeometry.Foundations.Statements.SenTheory.SenOperatorFamily
noncomputable section
open Classical Matrix
namespace PadicSections.G.SectionDatumSenTheory
section D
variable {l : ℕ} [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l)
abbrev NodeMatrixFamily (l r : ℕ) [Fact l.Prime] := PruferNode l r → Matrix (Fin 2) (Fin 2) ℂ_[l]
def bd (u : Fam l 2) (d : ℕ) (Y : NodeMatrixFamily l 2) : Fam l 2 := fun σ x => chi σ ^ d • (u σ x * (Y x).map σ * (u σ x)⁻¹) - Y x
structure TowerFamiliesCongruent (d : ℕ) (U U' c : Fam l 3) : Prop where
  isR : ∀ σ, IsIsometryFixingField k σ → (∀ i j, IsIwasawaFunction₂ E fun x => c σ x i j) ∧ (∀ x, U' σ x = U σ x + S E (x 2) ^ d • c σ x) ∧
    (∀ x, Wall x → U' σ x = U σ x) ∧ (d = 1 → ∀ x, c σ (w3 x) 1 0 = 0)
  congruentFamilyCocycle : ∀ x, Coc k fun σ => U' σ x
  sen : ∀ x, ¬ Wall x → sm x < 1 ∨ 2 < sm x →
    ∃ a : ℂ_[l], IsSen (fun σ => U σ x) (a • 1) ∧ IsSen (fun σ => U' σ x) (a • 1)
end D
def X1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (U U' : Fam l 3) (A B : PruferGroup l →+ PruferGroup l),
  RankTwoModuleDatum E k U A B → RankTwoModuleDatum E k U' A B → H0 U → H0 U' → Rel E k U U' → ∃ c, TowerFamiliesCongruent E k 1 U U' c
end PadicSections.G.SectionDatumSenTheory
