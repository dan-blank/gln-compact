import Mathlib
import AnabelianGeometry.Foundations.FuchsianUniformization.Statement
import AnabelianGeometry.Foundations.Statements.CanonicalModel.Reciprocity
noncomputable section
open Classical UpperHalfPlane NumberField IsDedekindDomain Topology
open scoped MatrixGroups
namespace PadicSections.G.ShimuraCanonicalModel
open PadicSections.Fuchs (FiniteAdelesOf₂ FiniteAdelicQuaternionAlgebra co IsIntegralQuaternion IsQuaternionUnitOneModLevel mr IsRationalImage IsTowerMeromorphicFunction MeromorphicFunctionField₂ IsCocompactFuchsian HasCentralStabilizer A3)
abbrev Qb : Type := algebraicClosure ℚ ℂ
def IsPadicPlaceOfComplex (p : ℕ) (O : ValuationSubring ℂ) : Prop := ∃ (_ : Fact p.Prime) (j : ℂ →+* ℂ_[p]), (∀ c, c ∈ O ↔ ‖j c‖ ≤ 1) ∧ ∀ z, z ∈ j.range ↔ IsAlgebraic ℚ_[p] z
def jj (g : SL(2, ℝ)) (h : ℍ) : ℂ := ((g 1 0 : ℝ) * (h : ℂ) + (g 1 1 : ℝ)) ^ 2
structure ShimuraDatum (G : Type) [Group G] where
  De : Subgroup (G × SL(2, ℝ))
  Z : Subgroup G
  V : ℕ+ → Subgroup G
  L : IntermediateField ℚ Qb
  pi : ℍ → ValuationSubring Qb → G
namespace ShimuraDatum
variable {G M : Type} [Group G] [Field M] [Algebra ℂ M] (S : ShimuraDatum G) (X : MeromorphicFunctionField₂ M)
def E (h : ℍ) : IntermediateField ℚ Qb := S.L ⊔ IntermediateField.adjoin ℚ {c | ∃ d ∈ S.De, d.2 • h = h ∧ (c : ℂ) = jj d.2 h}
end ShimuraDatum
end PadicSections.G.ShimuraCanonicalModel
