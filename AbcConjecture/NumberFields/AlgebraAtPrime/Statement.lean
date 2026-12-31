import AbcConjecture.NumberFields.AlgebraAtPrime.Defs

noncomputable section
namespace AbcNumberFields.A
open AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality

def SizeBounds : Prop := ∀ s l m κ d r : ℕ, 1 ≤ d → 2 ≤ r →
  r ^ 2 < kA d r s l m κ ∧ κ < kA d r s l m κ ∧ koszulDeg r s l m ≤ kA d r s l m κ

def BarRelMem : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m k : ℕ) (j : Fin 7), 1 ≤ k →
  bar p (depOne r m) (AbcFoundations.JetTheory.Kb p) (map (Int.castRingHom _) (rel r j)) ∈ relIdealOne p (AbcFoundations.JetTheory.Kb p) r m k

def CopyMapFacts : Prop := ∀ (p : ℕ) [Fact p.Prime] (d r m k : ℕ) (i : Fin d),
  (relIdealOne p (AbcFoundations.JetTheory.Kb p) r m k).map (copyMap p (AbcFoundations.JetTheory.Kb p) d r m i).toLinearMap ≤
      relIdealConj p (AbcFoundations.JetTheory.Kb p) d r m k ∧
    (∀ f : MvPolynomial (FieldLetter r) (AbcFoundations.JetTheory.Kb p), copyMap p _ d r m i (bar p (depOne r m) _ f) =
      bar p (depEmb d r m) _ (rename (fun y => (y, i)) f)) ∧
    ∀ (τ : FieldLetter r → ℝ) (x : ℝ) (Q : O (AbcFoundations.JetTheory.Kb p) (depOne r m)), Q ∈ weightedDegreeLE p (depOne r m) _ τ x →
      copyMap p _ d r m i Q ∈ weightedDegreeLE p (depEmb d r m) _ (fun y => τ y.1) x

def FlatDiv : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m : ℕ) (P : O (AbcFoundations.JetTheory.Kb p) (constDepth 2 (m + 1))),
  2 ≤ r → 2 * s + 1 ≤ l → r ^ 2 < p →
  P ∈ PolynomialClass p (AbcFoundations.JetTheory.Kb p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s →
  ∃ Pt : O (AbcFoundations.JetTheory.Kb p) (depOne r m),
    ev (p := p) (AbcFoundations.JetTheory.Kb p) (constDepth 2 (m + 1)) (powPoint p (AbcFoundations.JetTheory.Kb p) r m) P =
      (barVar p _ r m FieldLetter.al * barVar p _ r m FieldLetter.be) ^ flatExp r s l m * Pt ∧
    Pt ∈ weightedDegreeLE p (depOne r m) _ (towerIndicator {FieldLetter.a0}) ((TT m * (l + s) : ℕ) : ℝ) ∧
    Pt ∈ weightedDegreeLE p (depOne r m) _ (towerIndicator {FieldLetter.b0}) ((TT m * (l + s) : ℕ) : ℝ) ∧
    Pt ∈ weightedDegreeLE p (depOne r m) _ (towerIndicator {FieldLetter.al}) ((TT m * (l + 2 * s * r) : ℕ) : ℝ) ∧
    Pt ∈ weightedDegreeLE p (depOne r m) _ (towerIndicator {FieldLetter.be}) ((TT m * (l + 2 * s * r) : ℕ) : ℝ) ∧
    Pt ∈ weightedDegreeLE p (depOne r m) _ (towerIndicator ({FieldLetter.a0, FieldLetter.b0, FieldLetter.al, FieldLetter.be}ᶜ)) 0

def KoszulMem : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (P : O (AbcFoundations.JetTheory.Kb p) (constDepth 2 (m + 1)))
  (Pt : O (AbcFoundations.JetTheory.Kb p) (depOne r m)), 2 ≤ r → 2 * s + 1 ≤ l → r ^ 2 < p → koszulDeg r s l m ≤ k →
  P ∈ PolynomialClass p (AbcFoundations.JetTheory.Kb p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s →
  ev (p := p) (AbcFoundations.JetTheory.Kb p) (constDepth 2 (m + 1)) (powPoint p (AbcFoundations.JetTheory.Kb p) r m) P =
      (barVar p _ r m FieldLetter.al * barVar p _ r m FieldLetter.be) ^ flatExp r s l m * Pt →
  Pt ∈ (Submodule.span (AbcFoundations.JetTheory.Kb p) {barVar p _ r m FieldLetter.psi ^ (TT m * (l - (2 * s + 1)))} ⊔
    relIdealOne p (AbcFoundations.JetTheory.Kb p) r m k) * weightedDegreeLE p (depOne r m) _ 1 (koszulDeg r s l m)

def FirstStage : Prop := SizeBounds → BarRelMem → CopyMapFacts → FlatDiv → KoszulMem →
  ∀ (s l m κ d r k : ℕ), 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → kA d r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p →
  ∀ (h : MvPolynomial (Fin 2) (AbcFoundations.JetTheory.Kb p)) (δ : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ κ →
  bar p _ (AbcFoundations.JetTheory.Kb p) h ∈ PolyClassMulDegLe p (AbcFoundations.JetTheory.Kb p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ →
  ∀ τ : FieldLetter r → ℝ, (∀ x, 0 ≤ τ x) →
  bar p (depEmb d r m) _ (stageForm (AbcFoundations.JetTheory.Kb p) d r h κ δ 0) ∈
    (conjugateCoordStage p (AbcFoundations.JetTheory.Kb p) d r m k τ (gam d r s l m κ τ) (gg d s l m κ) 1 ⊔
      relIdealConj p (AbcFoundations.JetTheory.Kb p) d r m k) * weightedDegreeLE p (depEmb d r m) _ 1 ((kA d r s l m κ / 2 : ℕ) : ℝ)

end AbcNumberFields.A
