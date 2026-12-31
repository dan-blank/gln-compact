import AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldBaseChange.ClosureIdentification
import AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldBaseChange.Induction
import AnabelianGeometry.Foundations.FieldTheory.Derivations.Different
import AnabelianGeometry.Foundations.LFunctions.InducedEulerProduct.LocalFactor
import AnabelianGeometry.Foundations.FundamentalGroups.LevelTransport.Continuity
import AnabelianGeometry.Foundations.ClassFieldTheory.PPartGrowth.SeparableFixedElement
import AnabelianGeometry.Foundations.Curves.WeilDifferentials.Main
noncomputable section
open Classical Polynomial
namespace PadicSections.G.PurityGeneralLinear.ConjugateElement
open HE HR FunctionFieldLanglands CommonElement ClosureIdentification Induction₄ ProductFormulaTraceTheory.LocalFrobenius
variable {K K' : Type} [Field K] [Field K']
variable {H : Subgroup (GK K)} (T : Tr K' H)
variable {l p r : ℕ} [Fact l.Prime] {ka : Type} [Field ka] [Algebra ka K]
theorem unr (hB : ProductFormulaTraceTheory.IsFunctionFieldCharPrimeToEll l p ka K) (hH : ProductFormulaTraceTheory.IsOpenGaloisSubgroup₂ H) {s} (hs : s ≠ ⊤) {t} (t0 : t ≠ 0) (a : ProductFormulaTraceTheory.IsUniformizerFixedBy ⊤ s t) (b : ProductFormulaTraceTheory.IsUniformizerFixedBy H s t) {g} (hg : InertAt g s) : g ∈ H := by
  obtain ⟨k, -, -, e⟩ := (ProductFormulaTraceTheory.derivation_different_holds l p ka K hB ⊤ s isOpen_univ hs).2 H le_top (ProductFormulaTraceTheory.ee H s) hH (by simp [ProductFormulaTraceTheory.ee])
  have := e t t a b
  have h1 : ProductFormulaTraceTheory.ee H s = 1 := (pow_right_strictAnti₀ (zero_lt_iff.2 (by simpa using t0)) a.2.1).injective (by simpa using this.symm)
  exact Subgroup.relIndex_eq_one.1 h1 (Subgroup.subset_closure hg)
end PadicSections.G.PurityGeneralLinear.ConjugateElement
