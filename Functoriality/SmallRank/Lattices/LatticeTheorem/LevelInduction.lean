import Functoriality.SmallRank.Statements.SatoTate.Defs
import ForMathlib.Compatibility.Statements
import Functoriality.SmallRank.Algebra.LaurentPolynomials.MassAndWeights
import Functoriality.SmallRank.Algebra.LaurentPolynomials.LeadingTermUnits
import Functoriality.SmallRank.RepresentationTheory.BasedRings.GradedRingOfWords
section
open Filter Finset
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
namespace LevelDoubleInduction
variable {n : ℕ}

theorem up_mono (t : LevelTower₂ n) {m m' : ℕ} (h : m' ≤ m) (hU : t.Up m) : t.Up m' :=
  fun l hl => hU l (lt_of_lt_of_le hl h)

theorem top (t : LevelTower₂ n) (m : ℕ) (hK : StepLemmas) : ∀ᶠ M in D 0 m, t.P 0 m M := by
  have hP : ∀ M, t.P 0 m M := by
    intro M
    refine ⟨?_, ?_⟩
    · intro r hr
      simp at hr
    · exact hK.2.2.1 n (t.L m)
  unfold D
  rw [Filter.eventually_iSup]
  intro M0
  exact Filter.Eventually.of_forall hP

end LevelDoubleInduction

theorem ind (h1 : IndStep) (h2 : EdgeAtBaseLevel) (h3 : EdgeAtIntermediateLevel) (h4 : L6) (_h5 : DpL) : Ind := by
  intro n t m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hK hU hB
    have key : ∀ k l, l + k = m → ∀ᶠ M in D (m - l) l, t.P (m - l) l M := by
      intro k
      induction k with
      | zero =>
        intro l hl
        obtain rfl : l = m := by omega
        rw [Nat.sub_self]
        exact LevelDoubleInduction.top t l hK
      | succ k ihk =>
        intro l hl
        have hl0 : l < m := by omega
        have q := ihk (l + 1) (by omega)
        have e : t.Edge m l := by
          rcases Nat.eq_zero_or_pos l with rfl | h0
          · exact h2 n t m hK hU hl0 hB
          · exact h3 n t m l hK hU hB h0 hl0
              (ih l hl0 hK (LevelDoubleInduction.up_mono t hl0.le hU) hB) h4 q
        exact h1 n t m l hK hU hl0 q e
    intro l hl
    exact key (m - l) l (by omega)

end SchurFunctorLifts.LL
end
end
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace BlockAlternantProduct
variable {n : ℕ} {blk : Fin n → ℕ}

def Y (blk : Fin n → ℕ) (s : Perm (Fin n)) : Prop := ∀ i, blk (s i) = blk i

theorem Y.mul {s t : Perm (Fin n)} (hs : Y blk s) (ht : Y blk t) : Y blk (s * t) := fun i => by
  rw [Perm.mul_apply, hs, ht]

theorem Y.inv {s : Perm (Fin n)} (hs : Y blk s) : Y blk s⁻¹ := fun i => by
  have := hs (s⁻¹ i)
  simpa using this.symm

end BlockAlternantProduct
end SchurFunctorLifts
end
end
