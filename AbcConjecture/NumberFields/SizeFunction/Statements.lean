import AbcConjecture.NumberFields.SizeFunction.SizeInequalities
import AbcConjecture.NumberFields.Effective.Homogenization.StatementFractionCalculus

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC.Sized
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcFoundations.WittJets (LatticeWord relativeFinrank)
open AbcNumberFields.E AbcNumberFields.E.Homog

variable [Size]

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def IndexFitsDatum (x : Idx ι φ s k) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → (x.2.2.1 i f : ℕ) = g i f ∧ 1 ≤ g i f) ∧
  (∀ l, τ l + eC k / k ≤ mainTowerWeight₃ x l ∧ (mainTowerWeight₃ x l : ℝ) ≤ τ l + eC k / k + 3 / Size.sz k) ∧
  (∀ i : Fin s, γ i + 2 * eC k ≤ stageExponent₃ x i)

end

def C9 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → Large ι κ φ n s k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : Idx ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : TemplatePoint ι s (bT ι n s k) → TemplateTower ι κ φ s → ℤ),
    IndexFitsDatum x g τ γ → (∀ i, (ρ i).totalDegree ≤ k) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    Size.sz k < p → (Size.sz k : ℝ) ≤ N → N ^ 3 ≤ p → Cong p n y' (yv (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (P : Fin (mC k s (i + 1) N) → O (JetTheory.Kb p) (fun _ : ι => n)),
      (∀ a, P a ∈ newS p n k (fun c => aeval (uni p (fun _ : ι => n) (JetTheory.Kb p)) (ρ c)) τ γ
          (fun j f => bar p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) i) →
      ∀ R : O (JetTheory.Kb p) (templateDepth ι κ φ n s), R ∈ weightedDegreeLE p _ _ (towerIndicator (StageTowers κ i)) (muC k s (i + 1) * N) →
        R ∈ weightedDegreeLE p _ _ 1 (nuC k s (i + 1) * N) →
        ∃ h : (∏ a, emb (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ PolynomialsDegreeLT p (templateDepth ι κ φ n s) (JetTheory.Kb p) N,
          (⟨_, h⟩ : PolynomialsDegreeLT p (templateDepth ι κ φ n s) (JetTheory.Kb p) N) ∈ WordSpace₂ p (templateDepth ι κ φ n s) N y' (Kw κ n x i)

end AbcNumberFields.BlockC.Sized
