import Functoriality.SmallRank.GaloisRepresentations.SerreNebentypus.Deformations
import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.TracesAndEigenvalues
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp)
open EllipticTateModule (IsOpenKernelHom ez um SplC)
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.NebentypusTeichmullerLift
open Se Sm SerreFontaineMazurTraces
section
variable {p : ℕ} [Fact p.Prime]

theorem lt_iff {a : ℤ_[p]} : PadicInt.toZMod a = 0 ↔ ‖a‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]

theorem norm_of {a : ℤ_[p]} (h : PadicInt.toZMod a ≠ 0) : ‖a‖ = 1 :=
  le_antisymm (PadicInt.norm_le_one a) (not_lt.1 fun c => h (lt_iff.2 c))

theorem pm1 : ((p - 1 : ℕ) : ZMod p) ≠ 0 := by
  have pp : p.Prime := Fact.out
  rw [Nat.cast_sub pp.one_lt.le]
  simp

theorem ex_root (a : ℤ_[p]) (ha : PadicInt.toZMod a ≠ 0) : ∃ t : ℤ_[p], t ^ (p - 1) = 1 ∧ PadicInt.toZMod t = PadicInt.toZMod a := by
  have pp : p.Prime := Fact.out
  set f : ℤ_[p][X] := X ^ (p - 1) - 1 with hf
  have e1 : Polynomial.aeval a f = a ^ (p - 1) - 1 := by simp [hf]
  have e2 : Polynomial.aeval a (derivative f) = ((p - 1 : ℕ) : ℤ_[p]) * a ^ (p - 1 - 1) := by
    rw [hf, derivative_sub, derivative_one, sub_zero, derivative_X_pow]
    simp
  have n1 : ‖Polynomial.aeval a f‖ < 1 := by
    rw [e1, ← lt_iff, map_sub, map_pow, map_one, ZMod.pow_card_sub_one_eq_one ha, sub_self]
  have n2 : ‖Polynomial.aeval a (derivative f)‖ = 1 := norm_of (by
    rw [e2, map_mul, map_pow, map_natCast]
    exact mul_ne_zero pm1 (pow_ne_zero _ ha))
  obtain ⟨z, h1, h2, -, -⟩ := hensels_lemma (F := f) (a := a) (by rw [n2]; simpa using n1)
  rw [n2] at h2
  refine ⟨z, ?_, ?_⟩
  · have : Polynomial.aeval z f = z ^ (p - 1) - 1 := by simp [hf]
    rw [this] at h1
    exact sub_eq_zero.1 h1
  · have := lt_iff.2 h2
    rwa [map_sub, sub_eq_zero] at this

theorem root_uniq {s t : ℤ_[p]} (hs : s ^ (p - 1) = 1) (ht : t ^ (p - 1) = 1)
    (h : PadicInt.toZMod s = PadicInt.toZMod t) : s = t := by
  have pp : p.Prime := Fact.out
  have g := Commute.geom_sum₂_mul (Commute.all s t) (p - 1)
  rw [hs, ht, sub_self] at g
  rcases mul_eq_zero.1 g with g | g
  · exfalso
    have x0 : PadicInt.toZMod t ≠ 0 := fun c => by
      have := congrArg PadicInt.toZMod ht
      rw [map_pow, c, zero_pow (by have := pp.two_le; omega), map_one] at this
      exact zero_ne_one this
    have := congrArg PadicInt.toZMod g
    rw [map_sum, map_zero] at this
    have e : ∀ i ∈ Finset.range (p - 1), PadicInt.toZMod (s ^ i * t ^ (p - 1 - 1 - i)) = PadicInt.toZMod t ^ (p - 1 - 1) := by
      intro i hi
      rw [map_mul, map_pow, map_pow, h, ← pow_add]
      congr 1
      have := Finset.mem_range.1 hi
      omega
    rw [Finset.sum_congr rfl e, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    exact (mul_ne_zero pm1 (pow_ne_zero _ x0)) this
  · exact sub_eq_zero.1 g

theorem ex_unit (x : (ZMod p)ˣ) : ∃ t : ℤ_[p]ˣ, t ^ (p - 1) = 1 ∧ um p t = x := by
  have pp : p.Prime := Fact.out
  obtain ⟨a, ha⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) (x : ZMod p)
  obtain ⟨t, h1, h2⟩ := ex_root a (by rw [ha]; exact x.ne_zero)
  have n0 : p - 1 ≠ 0 := by have := pp.two_le; omega
  refine ⟨Units.ofPowEqOne t (p - 1) h1 n0, Units.ext (by simp), Units.ext ?_⟩
  show PadicInt.toZMod t = _
  rw [h2, ha]

def tc (x : (ZMod p)ˣ) : ℤ_[p]ˣ := (ex_unit x).choose
theorem teichmullerLift_pow_sub_one (x : (ZMod p)ˣ) : tc x ^ (p - 1) = 1 := (ex_unit x).choose_spec.1
theorem um_tc_eq_self (x : (ZMod p)ˣ) : um p (tc x) = x := (ex_unit x).choose_spec.2
theorem teichmullerLift_eq_of_pow_eq_one {x : (ZMod p)ˣ} {t : ℤ_[p]ˣ} (h : t ^ (p - 1) = 1) (hu : um p t = x) : tc x = t := by
  apply Units.ext
  refine root_uniq ?_ ?_ ?_
  · exact congrArg Units.val (teichmullerLift_pow_sub_one x) |>.trans (by simp)
  · exact congrArg Units.val h |>.trans (by simp)
  · exact congrArg Units.val ((um_tc_eq_self x).trans hu.symm)
theorem teichmullerLift_mul (x y : (ZMod p)ˣ) : tc (x * y) = tc x * tc y :=
  teichmullerLift_eq_of_pow_eq_one (by rw [mul_pow, teichmullerLift_pow_sub_one, teichmullerLift_pow_sub_one, one_mul]) (by rw [map_mul, um_tc_eq_self, um_tc_eq_self])
theorem teichmullerLift_one : tc (1 : (ZMod p)ˣ) = 1 := teichmullerLift_eq_of_pow_eq_one (one_pow _) (map_one _)
end

end TotallyRealModularity.NebentypusTeichmullerLift
