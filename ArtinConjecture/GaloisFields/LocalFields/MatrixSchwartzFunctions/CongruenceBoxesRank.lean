import ArtinConjecture.GaloisFields.Statements.MatrixSchwartzFunctions.EquivariantMap
import Functoriality.SmallRank.ClassFieldTheory.ArtinMap.Completions
set_option autoImplicit false
open Matrix WithZero IsDedekindDomain
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.CongruenceBoxRanks
variable {x : LocalCorrespondence.LF} {n : ℕ}

def ValuationLeExpNeg (k : ℕ) (a : x.K) : Prop := Valued.v a ≤ exp (-(k : ℤ))

theorem ValuationLeExpNeg.zero {k : ℕ} : ValuationLeExpNeg k (0 : x.K) := by simp [ValuationLeExpNeg]
theorem ValuationLeExpNeg.mul {k l : ℕ} {a b : x.K} (ha : ValuationLeExpNeg k a) (hb : ValuationLeExpNeg l b) : ValuationLeExpNeg (k + l) (a * b) := by
  rw [ValuationLeExpNeg, map_mul]
  exact (mul_le_mul' ha hb).trans (le_of_eq (by rw [← exp_add]; congr 1; omega))
theorem ValuationLeExpNeg.sum {k : ℕ} {ι : Type} (s : Finset ι) (f : ι → x.K) (h : ∀ i ∈ s, ValuationLeExpNeg k (f i)) : ValuationLeExpNeg k (∑ i ∈ s, f i) :=
  Valuation.map_sum_le _ h
theorem exists_unif (x : LocalCorrespondence.LF) : ∃ ϖ : x.Kˣ, RamanujanSelberg.Unif x.v ϖ := by
  obtain ⟨a, ha⟩ := x.v.valuedAdicCompletion_surjective x.F (exp (-1 : ℤ))
  have h0 : a ≠ 0 := by
    intro h; rw [h, map_zero] at ha; exact exp_ne_zero ha.symm
  exact ⟨Units.mk0 a h0, ha⟩
end ArtinGaloisProofs.CongruenceBoxRanks
