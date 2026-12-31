import Functoriality.SmallRank.Statements.SatoTate.Defs
import Functoriality.SmallRank.Algebra.LaurentPolynomials.MassAndWeights
section
open Filter Finset
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
namespace LatticeDescentStep
namespace T
variable {n : ℕ} (t : LevelTower₂ n)

def Lam (m : ℕ) (M0 : ℕ → ℤ) : (k l : ℕ) → (ℕ → ℤ) → (t.L l).B → Prop
  | 0, l, _, w => w = t.s (m - l) l (M0 + dl l)
  | k + 1, l, M, w => (t.L l).h (t.x l) w = M l ∧ ∃ c, 0 < (t.S l).classMultiplicity₂ w c ∧ Lam m M0 k (l + 1) M c

def Q (m : ℕ) (M0 : ℕ → ℤ) (G : Prop) (k l : ℕ) (M : ℕ → ℤ) : Prop :=
  (t.L l).Gd (t.s (m - l) l M) ∧ (∃ w, 0 < (t.L l).Tb (t.s (m - l) l M) w ∧ Lam t m M0 k l M w) ∧
    ∀ w, 0 < (t.L l).T (t.s (m - l) l M) w → Lam t m M0 k l M w → G

end T
end LatticeDescentStep

end SchurFunctorLifts.LL
end
end
