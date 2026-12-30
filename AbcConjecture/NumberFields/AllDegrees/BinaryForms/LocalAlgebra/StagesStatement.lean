import AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.FirstStageStatement
import AbcConjecture.NumberFields.AllDegrees.BinaryForms.Defs

noncomputable section
namespace AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Form
open AbcNumberFields.BinaryForm (formClassO aExp leadPow sizeBound stageSize)
open AbcNumberFields.BinaryForm.AlgebraAtPrime (ClassIsobaric)

def LevelZeroOne : Prop :=
  ∀ (K : Type) [Field K] (r : ℕ) (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (c : K), h ≠ 0 → h.IsHomogeneous δ → c ≠ 0 →
    ∃ Q₁ Q₂ Q₃ : MvPolynomial (Letter r) K,
      Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧ Q₃.totalDegree ≤ 2 * G + δ ∧
      C c ^ G * X Letter.numer ^ δ = aeval ![X Letter.numer, X Letter.denom] h * Q₁ + X Letter.numer ^ G * Q₂ +
        (X Letter.bezoutA * X Letter.numer + X Letter.bezoutB * X Letter.denom - C c) * Q₃

def SecondStep : Prop := BarRelMem → LevelZeroOne →
  ∀ q s l m κ r k : ℕ, 1 ≤ q → 2 ≤ r → sizeBound 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : Witt p) (θ : Fin q → Witt p) (s₀ n₀ M : Witt p), IsUnit M →
    ∀ (h : MvPolynomial (Fin 2) (JetTheory.Kb p)) (δ : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ κ →
    bar p (depOne r m) (JetTheory.Kb p) (X Letter.numer ^ (aExp q s l m + δ)) ∈
      (Submodule.span (JetTheory.Kb p) {bar p (depOne r m) (JetTheory.Kb p) (X Letter.numer) ^ formExp q s l m κ 1} ⊔
        relIdealOne p (JetTheory.Kb p) r m k (oneRelations p (JetTheory.Kb p) r (leadPow q m) g₀ θ s₀ n₀ M) ⊔
        Submodule.span (JetTheory.Kb p)
          {bar p (depOne r m) (JetTheory.Kb p) (X Letter.numer ^ aExp q s l m * aeval ![X Letter.numer, X Letter.denom] h)}) *
      weightedDegreeLE p (depOne r m) (JetTheory.Kb p) 1 ((sizeBound 1 q r s l m κ / 2 : ℕ) : ℝ)

def SecondDegrees : Prop :=
  ∀ (q s l m κ r : ℕ), 1 ≤ q → 2 ≤ r → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (δ : ℕ), δ ≤ κ →
    ∀ τ : Letter r → ℝ, (∀ x, 0 ≤ τ x) →
      bar p (depOne r m) K (X Letter.numer ^ (aExp q s l m + δ)) ∈ weightedDegreeLE p (depOne r m) K 1 (sizeBound 1 q r s l m κ : ℝ) ∧
      bar p (depOne r m) K (X Letter.numer ^ (aExp q s l m + δ)) ∈
        weightedDegreeLE p (depOne r m) K τ (stageSize 1 q r s l m κ (τ ∘ letterEmb r) 1)

end AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
