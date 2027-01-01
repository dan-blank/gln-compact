import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.Arcs (HasRoots FarRight eulerTw)
open GeneralLinearForms.WhittakerRays (IsUnramifiedCharacterOff)
variable {k : Type} [Field k] [NumberField k]

structure Cond [AdeleTopologyProperties k] (f : Form k) (S : Finset (Pl k)) (a : Pl k → ℕ) (l : (k →+* ℂ) → Multiset ℂ) : Prop where
  fin : ∀ v ∈ S, ∃ (μ : Measure (v.adicCompletion k)) (_ : μ.IsAddHaarMeasure) (c : ℤ → ℂ), LocalZetaFunction.HasScalarZetaCoefficients v μ f c ∧ LocalLevelBound.Ord c (a v)
  inf : ∀ σ, ∃ g : Form k, ConverseTheoremPreliminaries.Same f g ∧ RamanujanSelberg.HasInfinitesimalCharacter σ g.φ (l σ)
def analyticConductor (S : Finset (Pl k)) (a : Pl k → ℕ) (l : (k →+* ℂ) → Multiset ℂ) (y : ℝ) : ℝ :=
  (∏ v ∈ S, q v ^ a v) * ((∑ σ, l σ).map fun z => 1 + ‖z + y * I‖).prod
def Std (β : Sys k) (L : ℂ → ℂ) : Prop := Differentiable ℂ L ∧ FarRight fun s => L s = eulerTw 1 β s
variable (k) [AdeleTopologyProperties k]
structure St_cond : Prop where
  ex : ∀ (f : Form k) S, Eigen f → ∃ a l, Cond f S a l
  card : ∀ (f : Form k) S a l, Cond f S a l → ∀ σ, (l σ).card = f.n
  tw : ∀ (f : Form k) S α a l (y : ℝ), Par f S α → Cond f S a l →
    ∃ g : Form k, g.n = f.n ∧ Par g S (fun v => (α v).map (· * qs v (y * I))) ∧ Cond g S a fun σ => (l σ).map (· + y * I)
end GeneralLinearForms.Growth
