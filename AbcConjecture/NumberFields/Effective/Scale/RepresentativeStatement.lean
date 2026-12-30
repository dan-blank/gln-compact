import AbcConjecture.NumberFields.Effective.Scale.Defs

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact
open AbcNumberFields.G (Blk BlockVariableName)

def ShearMove : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} (K : Ctx d n), K.Nums → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B] (top bot : B → σ) (c : B → ℤ)
  (Z : σ → IVar) (z : σ → ℝ), Sep top bot → Fintype.card B ≤ K.Q → IsConfiguration₂ Z z 0 →
  (∀ β, |(c β : ℝ)| * Real.exp (z (bot β) + K.zX) ≤ Real.exp (z (top β))) →
  ∃ g : GG, Off (mvF g Z) (app (shA top bot c) Z) (K.π / 4)
def StepMove : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} (K : Ctx d n), K.Std → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IVar) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0) (y : A.M.F),
  K.CurveIn Z z α γ a y → K.S.Most K.μ fun q => ∀ m : ℕ, m * Real.log (q : ℕ) + z γ + K.zX ≤ z α →
    m * Real.log (q : ℕ) ≤ K.J → IsCarriedByNearlyFixingElement (A := A) (q := q) Z ((A.pl q).nu ((m : ℝ≥0) • y))
      (fun v => Function.update v α (v α + ((q : ℕ) : ℤ) ^ m * v γ)) (K.π / (K.Q : ℝ) ^ 20) (m * K.er 59)

def UpperBound : Prop := ∀ {A : Arith} (d : Degree A) (C J δ X Y : ℝ) (q : Nat.Primes) (Λ p : A.X q) (x : A.M.F)
  (T : A.M.Sub Unit) (R k : ℕ), d.BoxLaw C → 1 ≤ R → k ≤ R → A.Fin' x → HarderNarasimhan.IsIntegerLabel x R → A.Word T → (A.pl q).vol Λ = 0 →
  (A.pl q).vol p = 0 → 0 ≤ J → 0 ≤ δ → Real.log (q : ℕ) * dist p Λ ≤ J * (nrm x.ctr + δ) →
  Real.log (q : ℕ) * (A.pl q).b x Λ + J * ip x.ctr x.ctr - δ * J * nrm x.ctr ≤ Real.log (q : ℕ) * (A.pl q).b x p →
  -TwistedHeight₂ d q Λ (x ⊞₂ (k : ℝ≥0) • Fil.ind T) ≤ X → TwistedHeight₂ d q Λ x ≤ Y →
  k * Phi d q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * ip (Fil.ind T).ctr x.ctr + (k : ℝ) ^ 2 / 2 + δ * (2 * nrm x.ctr + k))
def IndexBound : Prop := ∀ {A : Arith} (d : Degree A) (J c eU eL eg : ℝ) (q : Nat.Primes) (Λ p : A.X q) (g : GG)
  (x x' : A.M.F) (S K : A.M.Sub Unit), A.Word S → A.Word K → (A.pl q).vol p = 0 → 0 ≤ J →
  (S ⊔ K) ⊓ x.step c ≤ K → S ≤ x'.step 0 →
  (∀ T, T = S ⊔ K ∨ T = S ⊓ K → Phi d q p T ≤ J * ip (Fil.ind T).ctr x.ctr + eU) →
  (∀ T, Phi d q Λ T + J * ip (Fil.ind T).ctr x.ctr - eL ≤ Phi d q p T) → Real.log (q : ℕ) * dist (g • p) p ≤ eg →
  iotaOff A q S K ≤ J * c * ValLat.rel S K - Phi d q (g • Λ) S - Phi d q Λ K + 4 + 2 * eU + 2 * eL + eg +
    J * (dist (g • x) x + 2 * dist x x')

end AbcNumberFields.E.Scale
