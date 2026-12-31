import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.ReductionKeepsMeets

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v
open FiniteLengthSystem
namespace Gr
variable {A : Arith} {dg : Degree A} {R : Reg}

instance (R : Reg) (j : ℕ) : Nonempty (R.Pm j) := (R.Pm_ne j).to_subtype
abbrev PrimeConeIndex (R : Reg) (j : ℕ) := R.Pm j × R.σ j
theorem most_eq (R : Reg) : R.most = mo R.U (PrimeConeIndex R) := by
  refine le_antisymm (fun s hs => mem_generate_of_mem ?_) (le_generate_iff.2 fun s hs => ?_)
  · exact Tendsto.congr (fun j => by unfold complementProportion; congr!) hs
  · exact Tendsto.congr (fun j => by unfold complementProportion; congr!) hs
abbrev PrimeConeLevelLattice (A : Arith) (R : Reg) := DependentFamilyLattice (I := fun j => R.Pm j) fun j P => Tm (A.res P.1) (R.σ j)
abbrev PrimeConeIndexLattice (A : Arith) (R : Reg) (j : ℕ) (i : PrimeConeIndex R j) := (A.res i.1.1).M.Sub Unit
theorem mean_const (P : Type) [Fintype P] [Nonempty P] (c : ℝ) : (weightAux P).1 * ∑ _p : P, c = c := by
  have : (card P : ℝ) ≠ 0 := Nat.cast_ne_zero.2 card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ this c
def redV (A : Arith) (R : Reg) (j : ℕ) : LengthPreservingMonotoneMap (T0 A R j) (PrimeConeLevelLattice A R j) where
  f := ⟨fun x P _ => A.red P.1 (x ()), fun _ _ h P _ => (A.red P.1).monotone (h ())⟩
  hv x := by
    refine Eq.trans (congrArg (fun a => (weightAux (R.Pm j)).1 * a) (Finset.sum_congr rfl fun P _ => ?_)) (mean_const (R.Pm j) (val x))
    rw [val_eq_inv_card_mul_length, val_eq_inv_card_mul_length]
    exact congrArg _ (A.reduction_length P.1 _)
  ht := funext fun P => funext fun _ => Arith.red_top P.1
def dsV (hM : ConeLatticeAuxiliaryStatement) (A : Arith) (R : Reg) (j : ℕ) : LengthPreservingMonotoneMap (DependentFamilyLattice (PrimeConeIndexLattice A R) j) (PrimeConeLevelLattice A R j) where
  f := ⟨fun x P => (hM _ (A.res P.1) (R.σ j)).ds.choose.f fun s => x (P, s),
    fun _ _ h P => (hM _ (A.res P.1) (R.σ j)).ds.choose.f.monotone fun s => h (P, s)⟩
  hv x := by
    refine (congrArg (fun a => (weightAux (R.Pm j)).1 * a) (Finset.sum_congr rfl fun P _ =>
      (hM _ (A.res P.1) (R.σ j)).ds.choose.hv _)).trans ?_
    change _ * ∑ P, ((weightAux (R.σ j)).1 * ∑ s, val (x (P, s))) = (weightAux (PrimeConeIndex R j)).1 * ∑ i, val (x i)
    rw [← Finset.mul_sum, ← mul_assoc, Fintype.sum_prod_type]
    simp only [weightAux, card_prod, Nat.cast_mul, mul_inv]
  ht := funext fun P => (hM _ (A.res P.1) (R.σ j)).ds.choose.ht
end Gr
end HeightLimitLattices
