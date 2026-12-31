import Mathlib
import AnabelianGeometry.Foundations.Statements.CurveModels.Constants
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac)
section D
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)
def GaussModel.IsResidueOrder (h : F) (s : M.SpecialFibrePlace → ℤ) : Prop := ∀ i, ∃ c E, IsPrincipalDivisorOf (M.red i (algebraMap Ω F c * h)) E ∧ ∀ W, s ⟨i, W⟩ = E W
def GaussModel.IsSupportedOverGoodPoints (E : HDiv Ω F) : Prop := ∀ Q ∈ E.support, ∃ w, M.Gd w ∧ M.PlaceReducesTo₂ Q w
def GaussModel.dg (E : HDiv Ω F) (i : Fin M.n) : ℤ := E.sum fun Q m => if ∃ W, M.PlaceReducesTo₂ Q ⟨i, W⟩ then m else 0
def GaussModel.ValuationRangeLe (M' : GaussModel b F) : Prop := Set.range M.V ⊆ Set.range M'.V
def HasDivisibleDivisor₂ (Ω : Type) [Field Ω] [Algebra Ω F] (p : ℕ) (f : F) : Prop := ∃ E : HDiv Ω F, IsPrincipalDivisorOf f (p • E)
def GaussModel.IsResiduallyPthPower (p : ℕ) (f : F) : Prop := ∀ i, ∃ h ≠ 0, (M.V i).valuation (h ^ p / f - 1) < 1
def GaussModel.IsFlow₂ {A : Type} [AddCommGroup A] (s : M.SpecialFibrePlace → A) : Prop := (∀ w, M.Gd w → s w = 0) ∧ (∀ w, ∑ᶠ w' ∈ {w' | M.SameChartValues w w'}, s w' = 0) ∧ ∀ i, ∑ᶠ W, s ⟨i, W⟩ = 0
def GaussModel.IsInheritedBadPlace (M' : GaussModel b F) (w' : M'.SpecialFibrePlace) : Prop := ∃ w : M.SpecialFibrePlace, ¬ M.Gd w ∧ M.V w.1 = M'.V w'.1 ∧ ∀ x, M.red w.1 x ∈ w.2.1 ↔ M'.red w'.1 x ∈ w'.2.1
end D
def GaussModelUnitStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (u : F) w Q (c : b.O), (∀ V, LiesOverGaussPoint₂ b u V → V ∈ Set.range M.V) → M.PlaceReducesTo₂ Q w → Val Q u c.1 → (∀ Q', M.PlaceReducesTo₂ Q' w → u ∈ Q'.1) ∧ ∀ w', M.SameChartValues w w' → u ∈ M.V w'.1
def GraphFlowStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (E V V' : Type) [Fintype E] [Fintype V] [Fintype V'] (a : E → V) (a' : E → V'),
  ((∀ (S : Set V) (S' : Set V'), (∀ e, a e ∈ S ↔ a' e ∈ S') → (S = ∅ ∧ S' = ∅) ∨ (S = Set.univ ∧ S' = Set.univ)) → Nonempty V' → ∃ t : ℕ,
    t + Fintype.card V + Fintype.card V' = Fintype.card E + 1 ∧ Nat.card {s : E → ZMod p // (∀ v, ∑ e with a e = v, s e = 0) ∧ ∀ v, ∑ e with a' e = v, s e = 0} = p ^ t ∧
    (AddSubgroup.closure {s : E → ZMod p | (∃ c, s = c ∘ a) ∨ ∃ c, s = c ∘ a'}).index = p ^ t) ∧
  ((∀ s : E → ZMod p, (∀ v, ∑ e with a e = v, s e = 0) → (∀ v, ∑ e with a' e = v, s e = 0) → s = 0) → ∀ (A : Type) [AddCommGroup A] (s : E → A),
    (∃ c c', s = c ∘ a + c' ∘ a') ∧ ((∀ v, ∑ e with a e = v, s e = 0) → (∀ v, ∑ e with a' e = v, s e = 0) → s = 0))
def GaussModelSubfieldStatementA : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ Q, Ac b.j k τ → ∃ (M' : GaussModel b F) (w : _), M.ValuationRangeLe M' ∧ (∀ σ, IsIsometryFixingField k σ → (τ σ).σ M'.t = M'.t) ∧ M'.Gd w ∧ M'.PlaceReducesTo₂ Q w
def HS : Prop := NoDefect₂ → SR
end PadicSections.G.LocalCurveModels
