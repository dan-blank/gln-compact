import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.CurveLawDefs

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Curve
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree

def CurveLabelLip : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : JetTheory.ResData p) (n : ℕ) (ξ : CombOver W n) (κ : ℝ) (ζ : Comb W n),
  IsFrameRule ζ ξ κ → CurveLawExact ξ κ → CurveLaw ξ κ

def CurveFromWitness : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : JetTheory.ResData p) (n : ℕ) (ξ : CombOver W n) (κ : ℝ) (ζ : Comb W n),
  IsFrameRule ζ ξ κ → HasWitnesses ξ κ → CurveLawExact ξ κ

def WitnessBox : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : JetTheory.ResData p) (n : ℕ) (ξ : CombOver W n) (κ : ℝ) (ζ : Comb W n),
  IsFrameRule ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → NameSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (Witt p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : Witt p)
    (a b₁ b₂ : σ × Fin n → ℝ≥0) (c₁ c₂ : HarderNarasimhan.CurveFiltration (HarderNarasimhan.Lev.frob (JetTheory.Kb p) p) W.M),
    Unif (fun ω α => Z α ω) → IsFrame w → Function.Injective (Sum.elim top bot) →
    IsWitness ξ κ Z w top bot N s a b₁ c₁ → IsWitness ξ κ Z w top bot N s a b₂ c₂ →
    IsWitness ξ κ Z w top bot N s a (b₁ + b₂) (c₁ ⊞₂ c₂)

def WitnessConst : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : JetTheory.ResData p) (n : ℕ) (ξ : CombOver W n) (κ : ℝ) (ζ : Comb W n),
  IsFrameRule ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → NameSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (Witt p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : Witt p)
    (a b : σ × Fin n → ℝ≥0), Unif (fun ω α => Z α ω) → IsFrame w → Function.Injective (Sum.elim top bot) →
    (∀ β j, b (top β, j) = b (bot β, j)) →
    IsWitness ξ κ Z w top bot N s a b (HarderNarasimhan.CurveFiltration.cst (HarderNarasimhan.Lev.frob (JetTheory.Kb p) p) (ξ Z w b))

open Classical in
def PlaneWitness : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : JetTheory.ResData p) (n : ℕ) (ξ : CombOver W n) (κ : ℝ) (ζ : Comb W n),
  IsFrameRule ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → NameSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (Witt p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : Witt p)
    (a : σ × Fin n → ℝ≥0) (β : B) (c : HarderNarasimhan.CurveFiltration (HarderNarasimhan.Lev.frob (JetTheory.Kb p) p) W.M),
    Unif (fun ω α => Z α ω) → IsFrame w → Function.Injective (Sum.elim top bot) →
    IsPlaneCurve ξ κ Z w (top β) (bot β) (planePart (top β) (bot β) a)
      (insert ((s.coeff 0 : JetTheory.Kb p)) (Finset.univ.image fun v => ((N v : Witt p).coeff 0 : JetTheory.Kb p))) c →
    IsWitness ξ κ Z w top bot N s a (planePart (top β) (bot β) a) c

end AbcNumberFields.DegreeFree.Continued.Curve
