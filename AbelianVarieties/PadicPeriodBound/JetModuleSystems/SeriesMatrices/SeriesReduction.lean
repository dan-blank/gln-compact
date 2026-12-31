import AbelianVarieties.PadicPeriodBound.JetModuleSystems.SeriesMatrices.SmallSubspaces
import AbelianVarieties.PadicPeriodBound.ConeSystems.RankAtMostPrimes

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MvPolynomial Module Vl
open MumfordTateTateForms.N (mx)
set_option linter.unusedSectionVars false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {O L k : Type} [CommRing O] [Field L] [Field k] (V : Type) (f : O →+* L) (f' : O →+* k)
abbrev kk (f : O →+* L) : MvPolynomial V O →+* LevelCoefficients V L := (algebraMap (MvPolynomial V L) _).comp (MvPolynomial.map f)
def FractionReductionSubring : Subring (LevelCoefficients V L × LevelCoefficients V k) where
  carrier := {c | ∃ P Q, MvPolynomial.map f' Q ≠ 0 ∧ c.1 * kk V f Q = kk V f P ∧ c.2 * kk V f' Q = kk V f' P}
  zero_mem' := ⟨0, 1, by simp⟩
  one_mem' := ⟨1, 1, by simp⟩
  neg_mem' := fun ⟨P, Q, n, a, c⟩ => ⟨-P, Q, n, by rw [map_neg, ← a, Prod.fst_neg, neg_mul], by rw [map_neg, ← c, Prod.snd_neg, neg_mul]⟩
  add_mem' := fun ⟨P, Q, n, a, c⟩ ⟨P', Q', n', a', c'⟩ => ⟨P * Q' + P' * Q, Q * Q', by rw [map_mul]; exact mul_ne_zero n n',
    by simp only [map_add, map_mul, ← a, ← a', Prod.fst_add]; ring, by simp only [map_add, map_mul, ← c, ← c', Prod.snd_add]; ring⟩
  mul_mem' := fun ⟨P, Q, n, a, c⟩ ⟨P', Q', n', a', c'⟩ => ⟨P * P', Q * Q', by rw [map_mul]; exact mul_ne_zero n n',
    by simp only [map_mul, ← a, ← a', Prod.fst_mul]; ring, by simp only [map_mul, ← c, ← c', Prod.snd_mul]; ring⟩
variable {V f f'}
theorem fractionImage_ne_zero {Q} (n : MvPolynomial.map f' Q ≠ 0) : kk V f' Q ≠ 0 := (FaithfulSMul.algebraMap_eq_zero_iff _ _).not.2 n
variable (h : Function.Injective f)
include h
theorem reductionGraph_snd_eq_zero {c} (m : c ∈ FractionReductionSubring V f f') (z : c.1 = 0) : c.2 = 0 := by
  obtain ⟨P, Q, n, a, c⟩ := m
  rw [z, zero_mul] at a
  rw [(map_eq_zero_iff _ (map_injective f h)).1 (by_contra fun n => fractionImage_ne_zero n a.symm), map_zero] at c
  exact (mul_eq_zero.1 c).resolve_right (fractionImage_ne_zero n)
variable (V f') in
def SeriesReductionSubring : Subring (LL V L × LL V k) where
  carrier := {x | ∀ r, (x.1.coeff r, x.2.coeff r) ∈ FractionReductionSubring V f f'}
  zero_mem' _ := zero_mem _
  one_mem' r := by simp only [Prod.fst_one, Prod.snd_one, HahnSeries.coeff_one]; split_ifs; exacts [one_mem _, zero_mem _]
  neg_mem' a r := neg_mem (a r)
  add_mem' a c r := add_mem (a r) (c r)
  mul_mem' {x y} a c r := by
    convert Subring.sum_mem _ fun p (_ : p ∈ Finset.antidiagonal x.1.isPWO_support y.1.isPWO_support r) => mul_mem (a p.1) (c p.2) using 1
    rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
    refine ⟨rfl, HahnSeries.coeff_mul.trans (Finset.sum_subset (fun p m => ?_) fun p m n => by_contra fun z => n ?_)⟩ <;>
      rw [Finset.mem_antidiagonal] at *
    exacts [⟨fun z => m.1 (reductionGraph_snd_eq_zero h (a _) z), fun z => m.2.1 (reductionGraph_snd_eq_zero h (c _) z), m.2.2⟩, ⟨left_ne_zero_of_mul z, right_ne_zero_of_mul z, m.2.2⟩]
section
variable {h} {x y : LL V L} {x' y' : LL V k} (a : (x, x') ∈ SeriesReductionSubring V f' h) (c : (y, y') ∈ SeriesReductionSubring V f' h)
include a c
theorem mul_mem_seriesReduction : (x * y, x' * y') ∈ SeriesReductionSubring V f' h := Prod.mk_mul_mk x y x' y' ▸ (SeriesReductionSubring V f' h).mul_mem a c
end
theorem sum_mem_seriesReduction {J : Type} {s : Finset J} {x : J → LL V L} {x' : J → LL V k} (m : ∀ i ∈ s, (x i, x' i) ∈ SeriesReductionSubring V f' h) : (∑ i ∈ s, x i, ∑ i ∈ s, x' i) ∈ SeriesReductionSubring V f' h := by
  rw [prod_mk_sum]; exact Subring.sum_mem _ m
variable [Fintype V] {ι κ σ : Type} [Fintype ι] [Fintype κ] [Fintype σ] {s : Option V → ℕ} {n : ℕ} {w u w' u' : ℝ}
end JetModuleSystems.S
