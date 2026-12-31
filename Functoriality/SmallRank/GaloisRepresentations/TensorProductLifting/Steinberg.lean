import Functoriality.SmallRank.Statements.MaassForms.HypothesesAndModel
import Functoriality.SmallRank.Assembly.GaloisComparison.ReducedHypotheses
import Functoriality.SmallRank.Assembly.GaloisComparison.NonScalarImage
import Functoriality.SmallRank.GaloisRepresentations.LiftingRings.SteinbergLocus

open scoped Matrix NumberField

namespace TensorProductLifting.ST
open GaloisComparison
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World

theorem exp_sub_one_pow {A : Type} [Ring A] [Algebra ℚ A] {M : A} {m j : ℕ} (h0 : M ^ m = 0)
    (h : M ^ j ≠ 0) : (IsNilpotent.exp M - 1) ^ j ≠ 0 := by
  let Y : A := ∑ i ∈ Finset.range m, ((i + 1 + 1).factorial : ℚ)⁻¹ • M ^ i
  have c : Commute M Y := Commute.sum_right _ _ _ fun i _ => ((Commute.refl M).pow_right i).smul_right _
  have e : IsNilpotent.exp M - 1 = M * (1 + M * Y) := by
    rw [IsNilpotent.exp_eq_sum (k := m + 1 + 1) (by rw [pow_succ, pow_succ, h0]; simp),
      Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Y, mul_add, Finset.mul_sum, mul_smul_comm, ← pow_succ']
    simp [add_comm]
  have u : IsUnit (1 + M * Y) := (c.isNilpotent_mul_right ⟨m, h0⟩).isUnit_one_add
  rw [e, Commute.mul_pow ((Commute.one_right M).add_right ((Commute.refl M).mul_right c))]
  exact fun z => h ((u.pow _).mul_left_eq_zero.1 z)

theorem cyclotomicCharacter_eq_one_of_mem_inertia₃ {l : ℕ} [Fact l.Prime] {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P)
    {g : G} (hg : g ∈ Ine P) : cyclotomicCharacter Qb l g.toRingEquiv = 1 := by
  have hp : l.Prime := Fact.out
  refine Units.ext ((PadicInt.ext_of_toZModPow).1 fun n => ?_)
  rw [cyclotomicCharacter.toZModPow, Units.val_one, map_one]
  symm
  refine modularCyclotomicCharacter.unique _ _ _ fun t ht => ?_
  have hz : (t : Qb) ^ l ^ n = 1 := by simpa using congrArg Units.val ((mem_rootsOfUnity _ _).1 ht)
  let y : Zb := ⟨t, IsIntegral.of_pow (pow_pos hp.pos n) (hz ▸ isIntegral_one)⟩
  have : g (t : Qb) = t := congrArg (fun x : Zb => (x : Qb)) (inertia_smul_rootOfUnity₃ (z := y) (r := l ^ n)
    (fun c => hl (hP.isPrime.mem_of_pow_mem n (by simpa using c)))
    (NumberField.RingOfIntegers.ext hz) hg)
  rw [ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod 1 hz, pow_one]
  exact this

variable {m : ℕ} {W : World m} {Q : ℕ → ℕ}

theorem commute_exp {A : Type} [Ring A] [Algebra ℚ A] {g M : A} (h : Commute g M) :
    Commute g (IsNilpotent.exp M) :=
  Commute.sum_right _ _ _ fun i _ => (h.pow_right i).smul_right _

theorem two_le_residueCard_of_isMaximal {k : Fld} {P : Ideal Zb} (hk : FiniteDimensional ℚ k) (hP : P.IsMaximal) :
    2 ≤ qq k P := by
  have := nf k
  have : Finite (𝓞 k ⧸ P.under (𝓞 k)) := Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot k P)
  have : Nontrivial (𝓞 k ⧸ P.under (𝓞 k)) :=
    Ideal.Quotient.nontrivial_iff.2 (Ideal.IsPrime.under _ P).ne_top
  exact Finite.one_lt_card

end TensorProductLifting.ST
