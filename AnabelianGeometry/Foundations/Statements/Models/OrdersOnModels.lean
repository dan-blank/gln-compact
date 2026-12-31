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
def GaussModel.IsSeminormal : Prop := ∀ u, u = M.t ∨ u = M.t⁻¹ → ∀ g : ∀ i, M.Fb i, (∀ w : M.SpecialFibrePlace, M.red w.1 u ∈ w.2.1 → ∃ c, ∀ w', M.SameChartValues w w' → Val w'.2 (g w'.1) c) →
  ∃ x ∈ IntegralOverChart b u, ∀ i, M.red i x = g i
def GaussModel.IsInheritedBadPlace (M' : GaussModel b F) (w' : M'.SpecialFibrePlace) : Prop := ∃ w : M.SpecialFibrePlace, ¬ M.Gd w ∧ M.V w.1 = M'.V w'.1 ∧ ∀ x, M.red w.1 x ∈ w.2.1 ↔ M'.red w'.1 x ∈ w'.2.1
def GaussModel.LargerModelsSeminormal : Prop := ∀ M' : GaussModel b F, M.ValuationRangeLe M' → M'.IsSeminormal ∧ (∀ i, M'.V i ∉ Set.range M.V → IsGenus κ (M'.Fb i) 0) ∧
  ∀ (N : ℕ) (s : M'.SpecialFibrePlace → ZMod N), M'.IsFlow₂ s → (∀ w, M.IsInheritedBadPlace M' w → s w = 0) → s = 0
end D
def GaussModelUnitStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (u : F) w Q (c : b.O), (∀ V, LiesOverGaussPoint₂ b u V → V ∈ Set.range M.V) → M.PlaceReducesTo₂ Q w → Val Q u c.1 → (∀ Q', M.PlaceReducesTo₂ Q' w → u ∈ Q'.1) ∧ ∀ w', M.SameChartValues w w' → u ∈ M.V w'.1
def Lc : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (p : ℕ) (f : F), IsFunField Ω F → p.Prime → p ≠ l → HasDivisibleDivisor₂ Ω p f → (∀ M : GaussModel b F, M.IsResiduallyPthPower p f) →
  ∃ (H : Finset F), ∃ δ < (1 : ℝ), ∀ Q : HPlace Ω F, ∃ h ∈ H, ∃ c, Val Q (h ^ p / f - 1) c ∧ ‖b.j c‖ ≤ δ
def GraphFlowStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (E V V' : Type) [Fintype E] [Fintype V] [Fintype V'] (a : E → V) (a' : E → V'),
  ((∀ (S : Set V) (S' : Set V'), (∀ e, a e ∈ S ↔ a' e ∈ S') → (S = ∅ ∧ S' = ∅) ∨ (S = Set.univ ∧ S' = Set.univ)) → Nonempty V' → ∃ t : ℕ,
    t + Fintype.card V + Fintype.card V' = Fintype.card E + 1 ∧ Nat.card {s : E → ZMod p // (∀ v, ∑ e with a e = v, s e = 0) ∧ ∀ v, ∑ e with a' e = v, s e = 0} = p ^ t ∧
    (AddSubgroup.closure {s : E → ZMod p | (∃ c, s = c ∘ a) ∨ ∃ c, s = c ∘ a'}).index = p ^ t) ∧
  ((∀ s : E → ZMod p, (∀ v, ∑ e with a e = v, s e = 0) → (∀ v, ∑ e with a' e = v, s e = 0) → s = 0) → ∀ (A : Type) [AddCommGroup A] (s : E → A),
    (∃ c c', s = c ∘ a + c' ∘ a') ∧ ((∀ v, ∑ e with a e = v, s e = 0) → (∀ v, ∑ e with a' e = v, s e = 0) → s = 0))
def S3 : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ), IsFunField Ω F → ∃ M : GaussModel b F, ∀ M', M.ValuationRangeLe M' → M'.LargerModelsSeminormal
def OnA : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (h : F) E s (N : ℕ), M.IsSeminormal → 0 < N → IsPrincipalDivisorOf h E → M.IsSupportedOverGoodPoints E → M.IsResidueOrder h s → (∀ w, ¬ M.Gd w → (N : ℤ) ∣ s w) →
  ∃ x E', IsPrincipalDivisorOf x E' ∧ M.IsSupportedOverGoodPoints E' ∧ ∀ i, N * M.dg E' i = M.dg E i
def OnB : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F), (∀ x, x ∈ M.SameComponentClasses ↔ ∃ E, M.IsSupportedOverGoodPoints E ∧ (∀ i, M.dg E i = 0) ∧ x = QuotientAddGroup.mk E) ∧ (M.LargerModelsSeminormal → ∀ M', M.ValuationRangeLe M' → M'.SameComponentClasses ≤ M.SameComponentClasses)
def GaussModelSubfieldStatementA : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ Q, Ac b.j k τ → ∃ (M' : GaussModel b F) (w : _), M.ValuationRangeLe M' ∧ (∀ σ, IsIsometryFixingField k σ → (τ σ).σ M'.t = M'.t) ∧ M'.Gd w ∧ M'.PlaceReducesTo₂ Q w
def HS : Prop := NoDefect₂ → SR
def BB : Prop := ∀ (l : ℕ) (κ F : Type) [Field κ] [IsAlgClosed κ] [Field F] [Algebra κ F], l.Prime → CharP κ l → Countable κ → IsFunField κ F →
  ∃ (I : Type) (x : I → F) (e : Module.Basis (Option (I × ℕ)) κ F), e none = 1 ∧ ∀ s j, e (some (s, j)) = x s ^ l ^ j
end PadicSections.G.LocalCurveModels
