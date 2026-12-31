import AbcConjecture.NumberFields.GridTemplates.Templates
import AbcConjecture.NumberFields.Effective.Homogenization.StatementFractionCalculus

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC.Gridded
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcFoundations.WittJets (LatticeWord relativeFinrank)
open AbcNumberFields.E AbcNumberFields.E.Homog

variable [Size]

def C9Y : Prop := C1f → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : TemplatePoint ι s (bT ι n s k) → TemplateTower ι κ φ s → ℤ), (∀ c, (ρ c).totalDegree ≤ k) →
    Cong p n y' (yv (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (B : Mon (fun _ : κ => n)) (A : O (JetTheory.Kb p) (templateDepth ι κ φ n s)) (DA : ℝ),
      3 * thC k s * N < deg p 1 B → A ∈ weightedDegreeLE p _ _ 1 DA → k * deg p 1 B + DA < N →
      MemWordSpace p N y' (Gam κ n i ⊓ RelationTowerWord κ n) (emb (κ := κ) (φ := φ) (s := s) p n
        (ev (JetTheory.Kb p) (fun _ : κ => n) (fun c => aeval (uni p (fun _ : ι => n) (JetTheory.Kb p)) (ρ c))
          (monomial B 1)) * A)

def TaylorExpansionAtCopy : Prop := C1f → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : TemplatePoint ι s (bT ι n s k) → TemplateTower ι κ φ s → ℤ),
    Cong p n y' (yv (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (C : O (JetTheory.Kb p) (fun _ : ι => n)) (A : O (JetTheory.Kb p) (templateDepth ι κ φ n s)) (DC DA : ℝ),
      0 < (i : ℕ) → C ∈ weightedDegreeLE p _ _ 1 DC → A ∈ weightedDegreeLE p _ _ 1 DA → DC + DA < N →
      ∃ S : Finset (Mon (fun _ : ι => n)), (∀ J ∈ S, deg p 1 J ≤ 2 * thC k s * N ∧
          embedCopy (κ := κ) (φ := φ) p i (D p (JetTheory.Kb p) J C) *
            ev (JetTheory.Kb p) (fun _ : ι => n) (dlt (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) ∈ weightedDegreeLE p _ _ 1 DC ∧
          ∀ i' : Fin s, i' < i → embedCopy (κ := κ) (φ := φ) p i (D p (JetTheory.Kb p) J C) *
            ev (JetTheory.Kb p) (fun _ : ι => n) (dlt (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) ∈
              weightedDegreeLE p _ _ (towerIndicator (StageTowers κ i')) (2 * thC k s * N)) ∧
        MemWordSpace p N y' (Gam κ n i) (emb (κ := κ) (φ := φ) (s := s) p n C * A -
          ∑ J ∈ S, embedCopy (κ := κ) (φ := φ) p i (D p (JetTheory.Kb p) J C) *
            ev (JetTheory.Kb p) (fun _ : ι => n) (dlt (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) * A)


section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def IndexFitsDatum (x : Idx ι φ s k) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → (x.2.2.1 i f : ℕ) = g i f ∧ 1 ≤ g i f) ∧
  (∀ l, τ l + eC k / k ≤ mainTowerWeight₂ x l ∧ (mainTowerWeight₂ x l : ℝ) ≤ τ l + eC k / k + 3 / Size.sz k) ∧
  (∀ i : Fin s, γ i + 2 * eC k ≤ stageExponent₂ x i)

open Classical in
def Gap (x : Idx ι φ s k) (dq : Fin s → φ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 0 ≤ dq i f) ∧
  (∀ i : Fin s, cutLetterExponent k s (i + 1) (stageExponent₂ x i) + cC k s (i + 1) * eC k ≤
      ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * placeExponent k s (i + 1) (x.2.2.1 i f)) ∧
  (∀ i : Fin s, ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
      dq i f * placeExponent k s (i + 1) (x.2.2.1 i f) ≤ cC k s (i + 1) * (k : ℝ) ^ 2 / 3)
end

def GridTemplatesWellFormed : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → Large ι κ φ n s k →
  k < Size.sz k ∧ ∀ x : Idx ι φ s k, (gridTemplate ι κ φ n s k x).IsWellFormedTemplate

def C8f : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (s k : ℕ), Fintype.card ι ≤ k → Fintype.card φ ≤ k → 1 ≤ k →
  s ≤ k → ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (dpt : ℕ → φ → ℝ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 ≤ dpt j f ∧ dpt j f ≤ 1 / 4) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * dpt j f) →
    ∃ x : Idx ι φ s k, IndexFitsDatum x g τ γ ∧ Gap x (fun i f => dpt i f) ∧
      ∀ (i : Fin s) (f : φ), x.2.2.2 i f = true ↔ (1 ≤ g i f ∧ 1 / (Size.sz k : ℝ) ≤ dpt i f)

def C9c : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : Idx ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ),
    IndexFitsDatum x g τ γ → (Size.sz k : ℝ) ≤ N → ∀ (i : Fin s) (m : ℕ) (P : Fin m → O (JetTheory.Kb p) (fun _ : ι => n)),
    (m : ℝ) ≤ cC k s (i + 1) * N → (∀ a, P a ∈ weightedDegreeLE p _ _ 1 k ⊓ weightedDegreeLE p _ _ τ (γ i)) →
    ∀ R : O (JetTheory.Kb p) (templateDepth ι κ φ n s), R ∈ weightedDegreeLE p _ _ (towerIndicator (StageTowers κ i)) (muC k s (i + 1) * N) →
      (∏ a, emb (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈
        weightedDegreeLT p (templateDepth ι κ φ n s) (JetTheory.Kb p) (fun l => (omT κ x i l : ℝ)) (cutLetterExponent k s (i + 1) (stageExponent₂ x i) * N)

def TemplateWeightLeOne : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (x : Idx ι φ s k), 1 ≤ k →
  ∀ l, (gridTemplate ι κ φ n s k x).τ l ≤ 1

end AbcNumberFields.BlockC.Gridded
