module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.WronskianStep
import AbcConjecture.Foundations.WittJets.WittPolynomials.Elimination.FrobeniusSubrings
import AbcConjecture.Foundations.WittJets.WittPolynomials.Elimination.LastNonzeroPower

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep dep' : ι → ℕ} {K : Type} [Field K]

variable (p K dep) in
def bar : MvPolynomial ι K →ₐ[K] O K dep := aeval fun l => (uni p dep K l).coeff 0 ^ p ^ (dep l - 1)

theorem D_mem_derivativeIdeal {c : ℝ} {Q R : O K dep} (h : R ∈ DerivativeIdeal₂ p c Q) (I : Mon dep) : D p K I R ∈ DerivativeIdeal₂ p (c + deg p 1 I) Q :=
  Elimination.D_mem_of_mem h I

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem bar_X (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    bar p dep K (X l) = X (Elimination.bot h0 l) ^ p ^ (dep l - 1) := by
  rw [bar, aeval_X, ← Elimination.uni_coeff (p := p) (Elimination.bot h0 l)]
  rfl

theorem bar_mem_dEq (h0 : ∀ l, 1 ≤ dep l) {f : MvPolynomial ι K} {δ : ℕ} (hf : f.IsHomogeneous δ) :
    bar p dep K f ∈ dEq p dep K 1 δ := by
  refine mem_dEq.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := Elimination.exists_of_mem_support (bar_X h0) hb
  rw [Elimination.deg_up_bot h0]
  exact congrArg Nat.cast (hf (mem_support_iff.1 ha))

theorem mem_span_cofactor_degree_le_of_mem_DI {c γ δ : ℝ} {Q R : O K dep} (hQ : Q ∈ dEq p dep K 1 γ) (hR : R ∈ dEq p dep K 1 δ)
    (h : R ∈ DerivativeIdeal₂ p c Q) :
    R ∈ Submodule.span K {x | ∃ I : Mon dep, deg p 1 I ≤ c ∧ ∃ A ∈ weightedDegreeLE p dep K 1 δ, x = D p K I Q * A} := by
  have hc := Elimination.comp_mem_span (δ := δ) hQ h 1
  rwa [mul_one, Elimination.comp_self hR] at hc

end AbcFoundations.WittJets.WittPolynomials
