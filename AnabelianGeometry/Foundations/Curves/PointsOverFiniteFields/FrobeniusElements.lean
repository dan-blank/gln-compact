import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusElementsAtPlace

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP (HE.Cl K) p]

def FrP (g : HE.GK K) (u : ValuationSubring (HE.Cl K)) (i : ℕ) : Prop :=
  (∀ a : HE.Cl K, g a ∈ u ↔ a ∈ u) ∧ ∀ a : HE.Cl K, a ∈ u → u.valuation (g a - a ^ (p ^ i)) < 1

theorem small_pow (u : ValuationSubring (HE.Cl K)) {x y : HE.Cl K} (h : u.valuation (x - y) < 1) (n : ℕ) :
    u.valuation (x ^ (p ^ n) - y ^ (p ^ n)) < 1 := by
  rw [← sub_pow_char_pow, map_pow]
  exact pow_lt_one₀ zero_le' h (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

theorem small_add (u : ValuationSubring (HE.Cl K)) {x y z : HE.Cl K} (h1 : u.valuation (x - y) < 1)
    (h2 : u.valuation (y - z) < 1) : u.valuation (x - z) < 1 := by
  have e : x - z = (x - y) + (y - z) := by ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h1 h2)

theorem isFrobeniusAtPlace_mul {g h : HE.GK K} {u : ValuationSubring (HE.Cl K)} {i j : ℕ} (hg : FrP p g u i) (hh : FrP p h u j) :
    FrP p (g * h) u (j + i) := by
  refine ⟨fun a => by rw [AlgEquiv.mul_apply, hg.1, hh.1], fun a ha => ?_⟩
  rw [AlgEquiv.mul_apply]
  have hz := (hh.1 a).2 ha
  refine small_add u (hg.2 _ hz) ?_
  have e : a ^ (p ^ (j + i)) = (a ^ (p ^ j)) ^ (p ^ i) := by rw [← pow_mul, ← pow_add]
  rw [e]
  exact small_pow p u (hh.2 a ha) i

theorem isFrobeniusAtPlace_pow {g : HE.GK K} {u : ValuationSubring (HE.Cl K)} {m : ℕ} (hg : FrP p g u m) (a : ℕ) :
    FrP p (g ^ a) u (m * a) := by
  induction a with
  | zero =>
    refine ⟨fun x => Iff.rfl, fun x hx => ?_⟩
    simp
  | succ a ih =>
    rw [pow_succ, show m * (a + 1) = m + m * a by ring]
    exact isFrobeniusAtPlace_mul p ih hg

end FrobeniusElementsAtPlace

end G
end PadicSections
