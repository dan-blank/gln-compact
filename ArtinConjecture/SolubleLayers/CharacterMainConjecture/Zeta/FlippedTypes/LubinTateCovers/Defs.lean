import ArtinConjecture.SolubleLayers.PadicPeriods.TestVector
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.Defs
import ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.FractionsDefs
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison
open Rec Filter Topology Function
set_option linter.unusedSectionVars false
variable {p f : ℕ} [Fact p.Prime] {K₀ κ : Type} [NormedField K₀] [NormedAlgebra ℚ_[p] K₀] [FiniteDimensional ℚ_[p] K₀]
  [Field κ] [Fintype κ] [CharP κ p] {B : P.Boundary p ℂ_[p]} {d : Type} [Fintype d] [DecidableEq d]

variable (p f K₀) in
structure Unr where
  e : ℕ → Emb p K₀
  r : Emb p K₀ → ℕ
  e_r : ∀ τ, e (r τ) = τ
  r_e : ∀ n, r (e n) = n % f
  t : K₀
  root : IsPrimitiveRoot t (p ^ f - 1)
  e_t : ∀ n, e n t = e 0 t ^ p ^ n
  basis : ∃ b : Module.Basis (Fin f) ℚ_[p] K₀, ∀ i, b i = t ^ i.1

variable (C : Rec.Cover p K₀ Unit)

variable {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [Algebra K₀ K] [IsScalarTower ℚ_[p] K₀ K]

end ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison
