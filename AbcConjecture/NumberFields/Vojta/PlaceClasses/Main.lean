module
public import AbcConjecture.NumberFields.Vojta.Taylor.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Types
open AbcFoundations AbcFoundations.WittJets.WittPolynomials NumberField Module AbcVojtaHyperbolicity
open AbcNumberFields.SharpDiscriminant.Core (Model)

def HasClassForms {γ Φ B : Type} {s : ℕ} (𝓜 : Model γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (𝒞 : Set (Class Φ B s)) (l D n k p₀ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ c : γ → WittVector p (JetTheory.Kb p), Satisfies I c →
    ∃ Q : O (JetTheory.Kb p) fun _ : Fin s => n, Q ≠ 0 ∧ Q ∈ weightedDegreeLE p _ _ 1 k ∧
      ∀ κ ∈ 𝒞, ∃ R, R ∈ weightedDegreeLE p _ _ 1 k ∧ κ.Form 𝓜 l D p n c Q R

end AbcNumberFields.V.Types
