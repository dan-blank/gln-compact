import AbcConjecture.NumberFields.Effective.Scale.Defs

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact
open AbcNumberFields.G (Blk BlockVariableName)

def IndexBound : Prop := ∀ {A : Arith} (d : Degree A) (J c eU eL eg : ℝ) (q : Nat.Primes) (Λ p : A.X q) (g : GG)
  (x x' : A.M.F) (S K : A.M.Sub Unit), A.Word S → A.Word K → (A.pl q).vol p = 0 → 0 ≤ J →
  (S ⊔ K) ⊓ x.step c ≤ K → S ≤ x'.step 0 →
  (∀ T, T = S ⊔ K ∨ T = S ⊓ K → Phi d q p T ≤ J * ip (Fil.ind T).ctr x.ctr + eU) →
  (∀ T, Phi d q Λ T + J * ip (Fil.ind T).ctr x.ctr - eL ≤ Phi d q p T) → Real.log (q : ℕ) * dist (g • p) p ≤ eg →
  iotaOff A q S K ≤ J * c * ValLat.rel S K - Phi d q (g • Λ) S - Phi d q Λ K + 4 + 2 * eU + 2 * eL + eg +
    J * (dist (g • x) x + 2 * dist x x')

end AbcNumberFields.E.Scale
