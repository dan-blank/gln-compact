import AbcConjecture.NumberFields.AlgebraAtPrime.Statement

noncomputable section
namespace AbcNumberFields.A
open AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality

def firstRelationRhs (r : ℕ) : MvPolynomial (FieldLetter r) ℤ := pw r 0 * (pw r 2 * X (FieldLetter.q 1) + X FieldLetter.be ^ r * pw r 1 * X (FieldLetter.q 2))
def secondRelationRhs (r : ℕ) : MvPolynomial (FieldLetter r) ℤ := pw r 1 * (pw r 2 * X (FieldLetter.q 0) - X FieldLetter.al ^ r * pw r 0 * X (FieldLetter.q 2))

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)
def shearMap : O K (depOne r m) →ₐ[K] O K (depOne r m) :=
  ev (p := p) K (depOne r m) fun y => if y = FieldLetter.a0 then uni p (depOne r m) K FieldLetter.a0 + aeval (uni p (depOne r m) K) (firstRelationRhs r)
    else if y = FieldLetter.b0 then uni p (depOne r m) K FieldLetter.b0 + aeval (uni p (depOne r m) K) (secondRelationRhs r) else uni p (depOne r m) K y
end

def coordZero {r m : ℕ} (y : FieldLetter r) : Var (depOne r m) := ⟨(y, 0), Nat.succ_pos m⟩

def InDivSet (p r s l m : ℕ) (a : Mon (depOne r m)) : Prop :=
  1 ≤ deg p (towerIndicator {FieldLetter.a0, FieldLetter.b0}) a ∨
    ∀ (v : Fin 3) (j : Fin (r ^ 2 + 1)), 2 ≤ AbcFoundations.WittJets.PrimeClasses.ex r j →
      (AbcFoundations.WittJets.PrimeClasses.ex r j - 1) * (TT m * (l - (2 * s + 1))) * p ^ m ≤ a (coordZero (FieldLetter.u v j))

def ShearSupport : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m : ℕ) (P : O (AbcFoundations.JetTheory.Kb p) (constDepth 2 (m + 1)))
  (Pt : O (AbcFoundations.JetTheory.Kb p) (depOne r m)), 2 ≤ r → 2 * s + 1 ≤ l → r ^ 2 < p →
  P ∈ PolynomialClass p (AbcFoundations.JetTheory.Kb p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s →
  ev (p := p) (AbcFoundations.JetTheory.Kb p) (constDepth 2 (m + 1)) (powPoint p (AbcFoundations.JetTheory.Kb p) r m) P =
      (barVar p _ r m FieldLetter.al * barVar p _ r m FieldLetter.be) ^ flatExp r s l m * Pt →
  ∀ a ∈ (shearMap p (AbcFoundations.JetTheory.Kb p) r m Pt).support, InDivSet p r s l m a

def FlatDegree : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m : ℕ) (Pt : O (AbcFoundations.JetTheory.Kb p) (depOne r m)),
  2 ≤ r → 2 * s + 1 ≤ l → Pt ∈ weightedDegreeLE p (depOne r m) _ (towerIndicator {FieldLetter.a0}) ((TT m * (l + s) : ℕ) : ℝ) →
  Pt ∈ weightedDegreeLE p (depOne r m) _ (towerIndicator {FieldLetter.b0}) ((TT m * (l + s) : ℕ) : ℝ) →
  Pt ∈ weightedDegreeLE p (depOne r m) _ (towerIndicator {FieldLetter.al}) ((TT m * (l + 2 * s * r) : ℕ) : ℝ) →
  Pt ∈ weightedDegreeLE p (depOne r m) _ (towerIndicator {FieldLetter.be}) ((TT m * (l + 2 * s * r) : ℕ) : ℝ) →
  Pt ∈ weightedDegreeLE p (depOne r m) _ (towerIndicator ({FieldLetter.a0, FieldLetter.b0, FieldLetter.al, FieldLetter.be}ᶜ)) 0 →
  Pt ∈ weightedDegreeLE p (depOne r m) _ 1 (((r + 1) * (2 * TT m * (l + s)) : ℕ) : ℝ) ∧
    Pt ∈ weightedDegreeLE p (depOne r m) _ (towerIndicator {FieldLetter.a0, FieldLetter.b0}) ((2 * TT m * (l + s) : ℕ) : ℝ)

end AbcNumberFields.A
