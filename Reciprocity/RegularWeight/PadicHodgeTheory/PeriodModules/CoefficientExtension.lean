import Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.DualNumberPeriods
import Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.KernelsAndMinors
import Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.BasePoint
import Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.Statements
import Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.FirstBlockPeriods
import Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.PeriodRingInjectivity
import Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.DeRhamEigenbasis
import Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.LocalStatements
import Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.FirstOrderDeformations
import Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.ClosedAndOpen
section

open scoped TensorProduct
open PadicHodge

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace PeriodRingLinearExtension
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section basic
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem frobenius_coefficientMap (a : A) : BreuilKisin.fB (p := p) A (BreuilKisin.aB (p := p) A a) = BreuilKisin.aB (p := p) A a := by
  simp only [BreuilKisin.fB, BreuilKisin.aB, RingHom.comp_apply, Mor.morphism_map_toBmax, Mor.morphism_map_coeff]; rfl

theorem galoisAction_coefficientMap₂ (g : Γ p) (a : A) : BreuilKisin.gB (p := p) A g (BreuilKisin.aB (p := p) A a) = BreuilKisin.aB (p := p) A a := by
  simp only [BreuilKisin.gB, BreuilKisin.aB, RingHom.comp_apply]
  exact W.σ_a g a

theorem frobenius_basePeriodInclusion (c : BmaxPlusWithCoefficients p ℤ_[p]) : BreuilKisin.fB (p := p) A (DualNumberPeriodSplitting.basePeriodInclusion A c) = DualNumberPeriodSplitting.basePeriodInclusion A (BreuilKisin.fB (p := p) ℤ_[p] c) :=
  (coeffMap_frobenius_comm _ c).symm

theorem galoisAction_basePeriodInclusion (g : Γ p) (c : BmaxPlusWithCoefficients p ℤ_[p]) : BreuilKisin.gB (p := p) A g (DualNumberPeriodSplitting.basePeriodInclusion A c) = DualNumberPeriodSplitting.basePeriodInclusion A (BreuilKisin.gB (p := p) ℤ_[p] g c) :=
  (coeffMap_galois_comm _ g c).symm

theorem jB_apply_aB (r : ℤ_[p]) : DualNumberPeriodSplitting.basePeriodInclusion A (BreuilKisin.aB (p := p) ℤ_[p] r) = BreuilKisin.aB (p := p) A (algebraMap ℤ_[p] A r) :=
  DualNumberPeriodSplitting.periodRingMap_coeff _ r

theorem zB_eq_jB_zB (c : ℤ_[p]) : W.zB p A c = DualNumberPeriodSplitting.basePeriodInclusion A (W.zB p ℤ_[p] c) := by
  simp only [W.zB, RingHom.comp_apply, Mor.morphism_map_toBmax, Mor.morphism_map_ainf]; rfl

theorem map_basePeriodInclusion {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] (x : A →ₐ[ℤ_[p]] A') (c : BmaxPlusWithCoefficients p ℤ_[p]) :
    (mx x).B (DualNumberPeriodSplitting.basePeriodInclusion A c) = DualNumberPeriodSplitting.basePeriodInclusion A' c := by
  rw [mx_B_mx_B_eq_comp, show x.comp (Algebra.ofId ℤ_[p] A) = Algebra.ofId ℤ_[p] A' from AlgHom.ext fun r => x.commutes r]
end basic

section coord
variable {A A' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A']
  (hA' : BreuilKisin.FF p A') {d : ℕ} (b : Module.Basis (Fin d) ℤ_[p] A')

def basisCombination (c : Fin d → BmaxPlusWithCoefficients p ℤ_[p]) : BmaxPlusWithCoefficients p A' := ∑ m, BreuilKisin.aB (p := p) A' (b m) * DualNumberPeriodSplitting.basePeriodInclusion A' (c m)

include hA' in
theorem basisCombination_bijective : Function.Bijective (basisCombination b) := ((BreuilKisin.fn p A' hA').2 _ b).B

def coord (u : BmaxPlusWithCoefficients p A') : Fin d → BmaxPlusWithCoefficients p ℤ_[p] := (Equiv.ofBijective _ (basisCombination_bijective hA' b)).symm u

theorem basisCombination_coord (u : BmaxPlusWithCoefficients p A') : basisCombination b (coord hA' b u) = u :=
  (Equiv.ofBijective _ (basisCombination_bijective hA' b)).apply_symm_apply u

theorem coord_basisCombination (c : Fin d → BmaxPlusWithCoefficients p ℤ_[p]) : coord hA' b (basisCombination b c) = c :=
  (Equiv.ofBijective _ (basisCombination_bijective hA' b)).symm_apply_apply c

theorem basisCombination_add (c c' : Fin d → BmaxPlusWithCoefficients p ℤ_[p]) : basisCombination b (c + c') = basisCombination b c + basisCombination b c' := by
  simp only [basisCombination, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]

theorem jB_mul_sumB (c0 : BmaxPlusWithCoefficients p ℤ_[p]) (c : Fin d → BmaxPlusWithCoefficients p ℤ_[p]) :
    DualNumberPeriodSplitting.basePeriodInclusion A' c0 * basisCombination b c = basisCombination b (fun m => c0 * c m) := by
  simp only [basisCombination, Finset.mul_sum, map_mul]
  exact Finset.sum_congr rfl fun m _ => by ring

theorem fB_apply_sumB (c : Fin d → BmaxPlusWithCoefficients p ℤ_[p]) :
    BreuilKisin.fB (p := p) A' (basisCombination b c) = basisCombination b (fun m => BreuilKisin.fB (p := p) ℤ_[p] (c m)) := by
  simp only [basisCombination, map_sum, map_mul, frobenius_coefficientMap, frobenius_basePeriodInclusion]

theorem gB_apply_sumB (g : Γ p) (c : Fin d → BmaxPlusWithCoefficients p ℤ_[p]) :
    BreuilKisin.gB (p := p) A' g (basisCombination b c) = basisCombination b (fun m => BreuilKisin.gB (p := p) ℤ_[p] g (c m)) := by
  simp only [basisCombination, map_sum, map_mul, galoisAction_coefficientMap₂, galoisAction_basePeriodInclusion]

theorem aB_sumB (w : A') (c0 : BmaxPlusWithCoefficients p ℤ_[p]) :
    BreuilKisin.aB (p := p) A' w * DualNumberPeriodSplitting.basePeriodInclusion A' c0 = basisCombination b (fun m => BreuilKisin.aB (p := p) ℤ_[p] (b.repr w m) * c0) := by
  conv_lhs => rw [← b.sum_repr w]
  simp only [basisCombination, map_sum, Finset.sum_mul, map_mul, jB_apply_aB, Algebra.smul_def]
  exact Finset.sum_congr rfl fun m _ => by ring

def coordinatewiseExtension (l : A' →ₗ[ℤ_[p]] A) : BmaxPlusWithCoefficients p A' →+ BmaxPlusWithCoefficients p A where
  toFun u := ∑ m, BreuilKisin.aB (p := p) A (l (b m)) * DualNumberPeriodSplitting.basePeriodInclusion A (coord hA' b u m)
  map_zero' := by
    have h0 : basisCombination b (0 : Fin d → BmaxPlusWithCoefficients p ℤ_[p]) = 0 := by simp [basisCombination]
    have : coord hA' b 0 = 0 := by rw [← h0, coord_basisCombination]
    simp [this]
  map_add' u v := by
    have : coord hA' b (u + v) = coord hA' b u + coord hA' b v := by
      rw [← basisCombination_coord hA' b u, ← basisCombination_coord hA' b v, ← basisCombination_add, coord_basisCombination, coord_basisCombination, coord_basisCombination]
    show ∑ m, _ * _ = ∑ m, _ * _ + ∑ m, _ * _
    rw [this]
    simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]

theorem coordinatewiseExtension_basisCombination (l : A' →ₗ[ℤ_[p]] A) (c : Fin d → BmaxPlusWithCoefficients p ℤ_[p]) :
    coordinatewiseExtension hA' b l (basisCombination b c) = ∑ m, BreuilKisin.aB (p := p) A (l (b m)) * DualNumberPeriodSplitting.basePeriodInclusion A (c m) := by
  simp only [coordinatewiseExtension, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coord_basisCombination]

theorem coordinatewiseExtension_period_mul (l : A' →ₗ[ℤ_[p]] A) (c0 : BmaxPlusWithCoefficients p ℤ_[p]) (u : BmaxPlusWithCoefficients p A') :
    coordinatewiseExtension hA' b l (DualNumberPeriodSplitting.basePeriodInclusion A' c0 * u) = DualNumberPeriodSplitting.basePeriodInclusion A c0 * coordinatewiseExtension hA' b l u := by
  rw [← basisCombination_coord hA' b u, jB_mul_sumB, coordinatewiseExtension_basisCombination, coordinatewiseExtension_basisCombination, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [map_mul]; ring

theorem coordinatewiseExtension_frobenius (l : A' →ₗ[ℤ_[p]] A) (u : BmaxPlusWithCoefficients p A') :
    coordinatewiseExtension hA' b l (BreuilKisin.fB (p := p) A' u) = BreuilKisin.fB (p := p) A (coordinatewiseExtension hA' b l u) := by
  rw [← basisCombination_coord hA' b u, fB_apply_sumB, coordinatewiseExtension_basisCombination, coordinatewiseExtension_basisCombination, map_sum]
  simp only [map_mul, frobenius_coefficientMap, frobenius_basePeriodInclusion]

theorem coordinatewiseExtension_galois (l : A' →ₗ[ℤ_[p]] A) (g : Γ p) (u : BmaxPlusWithCoefficients p A') :
    coordinatewiseExtension hA' b l (BreuilKisin.gB (p := p) A' g u) = BreuilKisin.gB (p := p) A g (coordinatewiseExtension hA' b l u) := by
  rw [← basisCombination_coord hA' b u, gB_apply_sumB, coordinatewiseExtension_basisCombination, coordinatewiseExtension_basisCombination, map_sum]
  simp only [map_mul, galoisAction_coefficientMap₂, galoisAction_basePeriodInclusion]

theorem coordinatewiseExtension_coefficient (l : A' →ₗ[ℤ_[p]] A) (w : A') (c0 : BmaxPlusWithCoefficients p ℤ_[p]) :
    coordinatewiseExtension hA' b l (BreuilKisin.aB (p := p) A' w * DualNumberPeriodSplitting.basePeriodInclusion A' c0) = BreuilKisin.aB (p := p) A (l w) * DualNumberPeriodSplitting.basePeriodInclusion A c0 := by
  rw [aB_sumB, coordinatewiseExtension_basisCombination]
  conv_rhs => rw [← b.sum_repr w, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, Algebra.smul_def, map_mul, map_mul, ← jB_apply_aB]
  ring

theorem coordinatewiseExtension_scalar_mul (ι : A →ₐ[ℤ_[p]] A') (l : A' →ₗ[ℤ_[p]] A) (hl : ∀ a w, l (ι a * w) = a * l w) (a : A)
    (u : BmaxPlusWithCoefficients p A') : coordinatewiseExtension hA' b l (BreuilKisin.aB (p := p) A' (ι a) * u) = BreuilKisin.aB (p := p) A a * coordinatewiseExtension hA' b l u := by
  rw [← basisCombination_coord hA' b u, coordinatewiseExtension_basisCombination]
  simp only [basisCombination, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← mul_assoc, ← map_mul, coordinatewiseExtension_coefficient, hl, map_mul, mul_assoc]

theorem p_pow_mul_eq_sum_coordinatewiseExtension (ι : A →ₐ[ℤ_[p]] A') {D K : ℕ} (l : Fin D → A' →ₗ[ℤ_[p]] A) (F : Fin D → A')
    (hr : ∀ w, ∑ j, ι (l j w) * F j = (p : A') ^ K * w) (u : BmaxPlusWithCoefficients p A') :
    (p : BmaxPlusWithCoefficients p A') ^ K * u = ∑ j, BreuilKisin.aB (p := p) A' (F j) * (mx ι).B (coordinatewiseExtension hA' b (l j) u) := by
  rw [← basisCombination_coord hA' b u]
  simp only [coordinatewiseExtension_basisCombination, map_sum, map_mul, DualNumberPeriodSplitting.periodRingMap_coeff, map_basePeriodInclusion, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [basisCombination, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have e := congrArg (BreuilKisin.aB (p := p) A') (hr (b m))
  simp only [map_sum, map_mul, map_pow, map_natCast] at e
  rw [← mul_assoc, ← e, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem eq_zero_of_coordinatewiseExtension_eq_zero (ι : A →ₐ[ℤ_[p]] A') {D K : ℕ} (l : Fin D → A' →ₗ[ℤ_[p]] A) (F : Fin D → A')
    (hr : ∀ w, ∑ j, ι (l j w) * F j = (p : A') ^ K * w) (u : BmaxPlusWithCoefficients p A') (h : ∀ j, coordinatewiseExtension hA' b (l j) u = 0) :
    u = 0 := by
  have := p_pow_mul_eq_sum_coordinatewiseExtension hA' b ι l F hr u
  simp only [h, map_zero, mul_zero, Finset.sum_const_zero] at this
  exact ((isUnit_p_bmaxPlus (p := p) (A := A')).pow K).mul_right_eq_zero.1 this
end coord

end
end PeriodRingLinearExtension
end PeriodModule
end
section

open PadicHodge PadicHodge.W

namespace PeriodModule
namespace CoefficientRingSplitting
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem norm_prime_lt_one₁₂ : ‖(p : Qp p)‖ < 1 := by rw [npQ]; exact norm_p_lt

theorem exists_norm_p_pow_mul_le_one (x : Qp p) : ∃ n : ℕ, ‖(p : Qp p) ^ n * x‖ ≤ 1 := by
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
    (norm_prime_lt_one₁₂ (p := p))).const_mul ‖x‖).eventually (ge_mem_nhds (by simp : _ < (1 : ℝ))) |>.exists
  exact ⟨n, by rw [norm_mul, norm_pow, mul_comm]; exact hn⟩

theorem norm_p_pow_mul_le_one_of_le (x : Qp p) {n k : ℕ} (h : ‖(p : Qp p) ^ n * x‖ ≤ 1) (hk : n ≤ k) :
    ‖(p : Qp p) ^ k * x‖ ≤ 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, mul_comm ((p : Qp p) ^ n), mul_assoc, norm_mul, norm_pow]
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (norm_prime_lt_one₁₂ (p := p)).le) (norm_nonneg _) h

theorem exists_forall_norm_p_pow_mul_le_one {ι : Type} [Fintype ι] (x : ι → Qp p) : ∃ N : ℕ, ∀ i, ‖(p : Qp p) ^ N * x i‖ ≤ 1 := by
  choose n hn using fun i => exists_norm_p_pow_mul_le_one (x i)
  exact ⟨Finset.univ.sup n, fun i => norm_p_pow_mul_le_one_of_le _ (hn i) (Finset.le_sup (Finset.mem_univ i))⟩

section split
variable {E E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E'] (h : E ≤ E')

def cfE (w : OE E') : E' := ⟨w, w.2.1⟩

theorem cfE_sum (w : OE E') : cfE w = ∑ m, algebraMap ℤ_[p] ℚ_[p] ((DualNumberPeriodSplitting.bO E').repr w m) • cfE (DualNumberPeriodSplitting.bO E' m) := by
  apply Subtype.ext
  conv_lhs => rw [cfE, ← (DualNumberPeriodSplitting.bO E').sum_repr w]
  simp only [cfE, Algebra.smul_def, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
    IntermediateField.coe_mul, IntermediateField.coe_algebraMap_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)]

theorem split_ex : ∃ (D K : ℕ) (l : Fin D → OE E' →ₗ[ℤ_[p]] OE E) (F : Fin D → OE E'),
    (∀ j a w, l j (inc h a * w) = a * l j w) ∧ ∀ w, ∑ j, inc h (l j w) * F j = (p : OE E') ^ K * w := by
  let _ := TowerBasisCoordinates.algE h
  have := TowerBasisCoordinates.isScalarTower_padic_fieldExtension h
  have : FiniteDimensional E E' := Module.Finite.of_restrictScalars_finite ℚ_[p] E E'
  have : Module.Free E E' := Module.Free.of_divisionRing E E'
  let G := Module.finBasis E E'
  let b' := DualNumberPeriodSplitting.bO E'
  let γ : Fin (Module.finrank E E') → OE E' → Qp p := fun j w => ((G.repr (cfE w) j : E) : Qp p)
  have hγ : ∀ j w, γ j w = ∑ m, algebraMap ℤ_[p] (Qp p) (b'.repr w m) * γ j (b' m) := by
    intro j w
    simp only [γ]
    rw [cfE_sum w, map_sum]
    simp only [← algebraMap_smul (↥E) (algebraMap ℤ_[p] ℚ_[p] _), map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, smul_eq_mul, AddSubmonoidClass.coe_finsetSum, IntermediateField.coe_mul,
      IntermediateField.coe_algebraMap_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)]
  have hγa : ∀ j (a : OE E) w, γ j (inc h a * w) = a * γ j w := by
    intro j a w
    have e : cfE (inc h a * w) = algebraMap E E' ⟨a, a.2.1⟩ * cfE w := Subtype.ext rfl
    simp only [γ]
    rw [e, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul, IntermediateField.coe_mul]
  have hγadd : ∀ j w w', γ j (w + w') = γ j w + γ j w' := by
    intro j w w'
    have e : cfE (w + w') = cfE w + cfE w' := Subtype.ext rfl
    simp only [γ, e, map_add, Finsupp.add_apply, IntermediateField.coe_add]
  have hγsumB : ∀ j (r : ℤ_[p]) w, γ j (r • w) = algebraMap ℤ_[p] (Qp p) r * γ j w := by
    intro j r w
    have e : cfE (r • w) = algebraMap ℤ_[p] ℚ_[p] r • cfE w := Subtype.ext (by
      simp [cfE, Algebra.smul_def, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)])
    simp only [γ, e, ← algebraMap_smul (↥E) (algebraMap ℤ_[p] ℚ_[p] r), map_smul, Finsupp.smul_apply, smul_eq_mul,
      IntermediateField.coe_mul, IntermediateField.coe_algebraMap_apply]
    rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)]
  have hrec : ∀ w : OE E', ∑ j, γ j w * ((G j : E') : Qp p) = w := by
    intro w
    have := congrArg (fun x : E' => (x : Qp p)) (G.sum_repr (cfE w))
    have e : ∀ y : E, (((algebraMap E E') y : E') : Qp p) = (y : Qp p) := fun _ => rfl
    simpa [Algebra.smul_def, cfE, γ, e] using this
  obtain ⟨N, hN⟩ := exists_forall_norm_p_pow_mul_le_one (fun jm : Fin (Module.finrank E E') × Fin (Module.finrank ℤ_[p] (OE E')) =>
    γ jm.1 (b' jm.2))
  obtain ⟨M, hM⟩ := exists_forall_norm_p_pow_mul_le_one (fun j => ((G j : E') : Qp p))
  have hmem : ∀ j w, (p : Qp p) ^ N * γ j w ∈ OE E := by
    intro j w
    rw [hγ, Finset.mul_sum]
    refine Subalgebra.sum_mem _ fun m _ => ?_
    rw [mul_left_comm]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      ⟨mul_mem (pow_mem (natCast_mem E p) N) (G.repr _ j).2, hN (j, m)⟩
  refine ⟨Module.finrank E E', N + M, fun j =>
    { toFun := fun w => ⟨_, hmem j w⟩
      map_add' := fun w w' => Subtype.ext (by
        change (p : Qp p) ^ N * γ j (w + w') = (p : Qp p) ^ N * γ j w + (p : Qp p) ^ N * γ j w'
        rw [hγadd, mul_add])
      map_smul' := fun r w => Subtype.ext (by
        change (p : Qp p) ^ N * γ j (r • w) = ((r • (⟨_, hmem j w⟩ : OE E) : OE E) : Qp p)
        rw [hγsumB, SetLike.val_smul, Algebra.smul_def]
        change _ = _ * ((p : Qp p) ^ N * γ j w)
        ring) },
    fun j => ⟨(p : Qp p) ^ M * ((G j : E') : Qp p), mul_mem (pow_mem (natCast_mem E' p) M) (G j).2, hM j⟩,
    fun j a w => Subtype.ext ?_, fun w => Subtype.ext ?_⟩
  · change (p : Qp p) ^ N * γ j (inc h a * w) = (a : Qp p) * ((p : Qp p) ^ N * γ j w)
    rw [hγa]; ring
  · rw [AddSubmonoidClass.coe_finsetSum]
    change ∑ j, (p : Qp p) ^ N * γ j w * ((p : Qp p) ^ M * ((G j : E') : Qp p)) = (p : Qp p) ^ (N + M) * w
    rw [pow_add, ← hrec w, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
end split

end
end CoefficientRingSplitting
end PeriodModule
end
section

open scoped Matrix
open PadicHodge

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace PeriodVanishingAscent
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section tr
variable {E E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E'] (hE : E ≤ E')
  (l : OE E' →ₗ[ℤ_[p]] OE E) (hl : ∀ a w, l (inc hE a * w) = a * l w)

abbrev cLam : BmaxPlusWithCoefficients p (OE E') →+ BmaxPlusWithCoefficients p (OE E) := PeriodRingLinearExtension.coordinatewiseExtension (DualNumberPeriodSplitting.ff_ringOfIntegers (E := E')) (DualNumberPeriodSplitting.bO E') l

theorem cLam_p (g : ℕ) (u : BmaxPlusWithCoefficients p (OE E')) : cLam l ((p : BmaxPlusWithCoefficients p (OE E')) ^ g * u) = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * cLam l u := by
  have := PeriodRingLinearExtension.coordinatewiseExtension_period_mul DualNumberPeriodSplitting.ff_ringOfIntegers (DualNumberPeriodSplitting.bO E') l ((p : BmaxPlusWithCoefficients p ℤ_[p]) ^ g) u
  simpa only [map_pow, map_natCast] using this

theorem cLam_padicInt_mul (c : ℤ_[p]) (u : BmaxPlusWithCoefficients p (OE E')) :
    cLam l (W.zB p (OE E') c * u) = W.zB p (OE E) c * cLam l u := by
  rw [PeriodRingLinearExtension.zB_eq_jB_zB (A := OE E') c, PeriodRingLinearExtension.zB_eq_jB_zB (A := OE E) c]
  exact PeriodRingLinearExtension.coordinatewiseExtension_period_mul DualNumberPeriodSplitting.ff_ringOfIntegers (DualNumberPeriodSplitting.bO E') l _ u

include hl in
theorem gal_tr {ι : Type} [Fintype ι] {H : Subgroup (Γ p)} {V : Γ p → Matrix ι ι (OE E)}
    {V' : Γ p → Matrix ι ι (OE E')} (hV : ∀ h ∈ H, V' h = (V h).map (inc hE)) {g : ℕ} {z : ι → BmaxPlusWithCoefficients p (OE E')}
    (hz : ∀ h ∈ H, (V' h).map (BreuilKisin.aB (OE E')) *ᵥ (fun i => BreuilKisin.gB (OE E') h (z i)) = (W.zB p (OE E') (chi h) ^ g) • z) :
    ∀ h ∈ H, (V h).map (BreuilKisin.aB (OE E)) *ᵥ (fun i => BreuilKisin.gB (OE E) h (cLam l (z i))) =
      (W.zB p (OE E) (chi h) ^ g) • fun i => cLam l (z i) := by
  intro γ hγ
  funext i
  have := congrArg (cLam l) (congrFun (hz γ hγ) i)
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, map_sum, hV γ hγ] at this ⊢
  rw [← map_pow, cLam_padicInt_mul] at this
  rw [← map_pow, ← this]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PeriodRingLinearExtension.coordinatewiseExtension_scalar_mul DualNumberPeriodSplitting.ff_ringOfIntegers (DualNumberPeriodSplitting.bO E') (inc hE) l hl, PeriodRingLinearExtension.coordinatewiseExtension_galois]

theorem phi_tr {ι : Type} {g : ℕ} {z : ι → BmaxPlusWithCoefficients p (OE E')} (hz : ∀ i, BreuilKisin.fB (OE E') (z i) = (p : BmaxPlusWithCoefficients p (OE E')) ^ g * z i) :
    ∀ i, BreuilKisin.fB (OE E) (cLam l (z i)) = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * cLam l (z i) := fun i => by
  rw [← PeriodRingLinearExtension.coordinatewiseExtension_frobenius, hz i, cLam_p]

end tr

section ex
variable {E E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E'] (hE : E ≤ E')

theorem ex_nz {ι : Type} (z : ι → BmaxPlusWithCoefficients p (OE E')) (hz : z ≠ 0) : ∃ l : OE E' →ₗ[ℤ_[p]] OE E,
    (∀ a w, l (inc hE a * w) = a * l w) ∧ (fun i => cLam l (z i)) ≠ 0 := by
  obtain ⟨D, K, l, F, hl, hr⟩ := CoefficientRingSplitting.split_ex hE
  by_contra hc
  simp only [not_exists, not_and, not_not] at hc
  refine hz (funext fun i => PeriodRingLinearExtension.eq_zero_of_coordinatewiseExtension_eq_zero DualNumberPeriodSplitting.ff_ringOfIntegers (DualNumberPeriodSplitting.bO E') (inc hE) l F hr (z i) fun j => ?_)
  exact congrFun (hc (l j) (hl j)) i

end ex

end
end PeriodVanishingAscent
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace ExactOrderAscent
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem iota_mul {A : Type} [CommRing A] [Algebra ℤ_[p] A] (a b : BmaxPlusWithCoefficients p A) :
    iota p A (a * b) = iota p A a * iota p A b := by
  unfold iota
  split_ifs with h
  · simp [map_mul]
  · simp

end
end ExactOrderAscent
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge

namespace PeriodModule
namespace WedgeCrystallineVector
noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
open SemistableToCrystallineMap

theorem inCris_galois (g : Γ p) (y : EichlerShimuraIwahori.BQ p) : inCris (algClosureTensorMap (σB g) y) = algClosureTensorMap (σS g) (inCris y) :=
  PadicHodge.W.cmap_tmap_eq_tmap_cmap (fun x => (PadicHodge.W.galois_bst_C g x).symm) y

theorem inCris_frobenius (y : EichlerShimuraIwahori.BQ p) : inCris (coeffTensorMap (Qp p) (φB (p := p)) y) = algClosureTensorMap φS (inCris y) :=
  PadicHodge.W.cmap_tmap_eq_tmap_cmap (a := φB) (fun x => (PadicHodge.W.φS_C x).symm) y

theorem inCris_frobenius_iterate (k : ℕ) (y : EichlerShimuraIwahori.BQ p) : inCris ((coeffTensorMap (Qp p) (φB (p := p)) ^ k) y) = (algClosureTensorMap φS ^ k) (inCris y) := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih => rw [pow_succ, AlgHom.mul_apply, ih, inCris_frobenius, pow_succ, AlgHom.mul_apply]

theorem inCris_mulVec_galois {ι : Type} [Fintype ι] (g : Γ p) (M : Matrix ι ι (Qp p)) (z : ι → EichlerShimuraIwahori.BQ p) :
    (fun s => inCris ((M.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) *ᵥ fun t => algClosureTensorMap (σB g) (z t)) s)) =
      M.map (algebraMap (Qp p) (BstTensorQpBar p)) *ᵥ fun t => algClosureTensorMap (σS g) (inCris (z t)) := by
  funext s
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, AlgHom.commutes, inCris_galois]

abbrev VqW {E : PadicCoeffField p} (i : ℕ) (ρ : Γ p → GL (Fin m) (OE E)) (η : Γ p → (OE E)ˣ) (g : Γ p) :
    Matrix (Sub m i) (Sub m i) (Qp p) :=
  twistedExteriorPower₂ i (fun h => (toL ρ h).val) (fun h => Units.map (OE E).val.toMonoidHom (η h)) g

theorem twisted_matrix_action_tmap_eq {ι : Type} [Fintype ι] (g : Γ p) (c : (Qp p)ˣ) (M : Matrix ι ι (Qp p)) (z : ι → EichlerShimuraIwahori.BQ p)
    (e' : EichlerShimuraIwahori.BQ p) :
    (((c⁻¹ : (Qp p)ˣ) : Qp p) • M).map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) *ᵥ (fun s => algClosureTensorMap (σB g) (z s * e')) =
      fun s => (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) ((c⁻¹ : (Qp p)ˣ) : Qp p) * algClosureTensorMap (σB g) e') *
        (M.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) *ᵥ fun s => algClosureTensorMap (σB g) (z s)) s := by
  funext s
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem crV {E : PadicCoeffField p} {H : Subgroup (Γ p)} {f : ℕ} (i : Fin (m + 1)) {ρ : Γ p → GL (Fin m) (OE E)}
    {η : Γ p → (OE E)ˣ} {a : Fin (m + 1) → Qp p} {ew : Γ p → ℤ} {r : Γ p → Matrix (Fin m) (Fin m) (Qp p)}
    {N : Matrix (Fin m) (Fin m) (Qp p)}
    (hW : IsWeilDeligneRepOf H (toL ρ) r N) (hF : SemistableCompatibility.IsSemistableWithWeilDeligneFlag H f (toL ρ) a) (ha : a 0 = 1) (hη : Classicality.IsCrystallineCharacter H f η (a i) ew) :
    ∃ (H' : Subgroup (Γ p)) (v : Sub m i.val → EichlerShimuraIwahori.BQ p), IsOpen (H' : Set (Γ p)) ∧ H' ≤ H ∧ v ≠ 0 ∧
      (∀ g, (g ∈ H' ∨ (g ∈ H ∧ Deg g 0 0)) →
        (VqW i.val ρ η g).map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) *ᵥ (fun s => algClosureTensorMap (σB g) (v s)) = v) ∧
      (∀ g ∈ H, Deg g 0 f → (fun s => (coeffTensorMap (Qp p) (φB (p := p)) ^ f)
        (((VqW i.val ρ η g).map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) *ᵥ fun s => algClosureTensorMap (σB g) (v s)) s)) = v) := by
  obtain ⟨H', ω, hH'o, hle, hω0, hN, hinv, hfr⟩ := SemistablePeriodColumn.exists_semistable_eigencolumn hW hF ha i
  obtain ⟨e, e', he, hηg, hηφ⟩ := InitialSegmentCompound.exists_character_period H f η (a i) hη.2.2.1
  set z : Sub m i.val → EichlerShimuraIwahori.BQ p := fun s => bstToBcris (ω s)
  have hz : ∀ s, ω s = inCris (z s) := fun s => eq_inCris_of_monodromy_eq_zero (hN s)
  have zinv : ∀ g, (g ∈ H' ∨ (g ∈ H ∧ Deg g 0 0)) → (cmp i.val (toL ρ g).val).map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) *ᵥ
      (fun s => algClosureTensorMap (σB g) (z s)) = z := fun g hg => by
    funext s
    apply inCris_injective
    rw [congrFun (inCris_mulVec_galois g _ z) s]
    simp only [← hz]
    exact congrFun (hinv g hg) s
  have zfr : ∀ g ∈ H, Deg g 0 f → ∀ s, (coeffTensorMap (Qp p) (φB (p := p)) ^ f)
      (((cmp i.val (toL ρ g).val).map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) *ᵥ fun s => algClosureTensorMap (σB g) (z s)) s) =
        z s * algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (a i) := fun g hg hd s => by
    apply inCris_injective
    rw [inCris_frobenius_iterate, congrFun (inCris_mulVec_galois g _ z) s, map_mul, AlgHom.commutes]
    simp only [← hz]
    exact congrFun (hfr g hg hd) s
  have he'φ : algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (a i) * (coeffTensorMap (Qp p) (φB (p := p)) ^ f) e' = e' := by
    have h1 : InitialSegmentCompound.frobeniusPowAlgHom f e * InitialSegmentCompound.frobeniusPowAlgHom f e' = 1 := by rw [← map_mul, he, map_one]
    rw [hηφ] at h1
    calc algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (a i) * (coeffTensorMap (Qp p) (φB (p := p)) ^ f) e'
        = algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (a i) * InitialSegmentCompound.frobeniusPowAlgHom f e' * (e * e') := by rw [he, mul_one]
      _ = (e * algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (a i) * InitialSegmentCompound.frobeniusPowAlgHom f e') * e' := by ring
      _ = e' := by rw [h1, one_mul]
  have hr : ∀ g ∈ H, algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (((Units.map (OE E).val.toMonoidHom (η g))⁻¹ : (Qp p)ˣ) : Qp p) *
      algClosureTensorMap (σB g) e' = e' := fun g hg => by
    set a0 := algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)
    set σ : EichlerShimuraIwahori.BQ p →ₐ[Qp p] EichlerShimuraIwahori.BQ p := algClosureTensorMap (σB g)
    set c : (Qp p)ˣ := Units.map (OE E).val.toMonoidHom (η g)
    have h1 : σ e * σ e' = 1 := by rw [← map_mul, he, map_one]
    have h2 : a0 ((c⁻¹ : (Qp p)ˣ) : Qp p) * a0 (c : Qp p) = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    have h3 := hηg g hg
    calc a0 ((c⁻¹ : (Qp p)ˣ) : Qp p) * σ e' = a0 ((c⁻¹ : (Qp p)ˣ) : Qp p) * σ e' * (e * e') := by rw [he, mul_one]
      _ = a0 ((c⁻¹ : (Qp p)ˣ) : Qp p) * σ e' * ((a0 (c : Qp p) * σ e) * e') := by rw [h3]
      _ = (a0 ((c⁻¹ : (Qp p)ˣ) : Qp p) * a0 (c : Qp p)) * (σ e * σ e') * e' := by ring
      _ = e' := by rw [h1, h2, one_mul, one_mul]
  refine ⟨H', fun s => z s * e', hH'o, hle, fun h0 => hω0 (funext fun s => ?_), fun g hg => ?_, fun g hg hd => ?_⟩
  · have := congrFun h0 s
    simp only [Pi.zero_apply] at this ⊢
    rw [hz s, show z s = z s * e' * e by rw [mul_assoc, mul_comm e' e, he, mul_one], this, zero_mul, map_zero]
  · have gH : g ∈ H := hg.elim (fun h => hle h) (fun h => h.1)
    rw [VqW, twistedExteriorPower₂, twisted_matrix_action_tmap_eq, hr g gH, zinv g hg]
    funext s; exact mul_comm _ _
  · rw [VqW, twistedExteriorPower₂, twisted_matrix_action_tmap_eq, hr g hg]
    funext s
    rw [map_mul, zfr g hg hd s]
    calc (coeffTensorMap (Qp p) (φB (p := p)) ^ f) e' * (z s * algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (a i))
        = (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (a i) * (coeffTensorMap (Qp p) (φB (p := p)) ^ f) e') * z s := by ring
      _ = z s * e' := by rw [he'φ, mul_comm]

end
end WedgeCrystallineVector
end PeriodModule
end
section

open scoped Matrix TensorProduct
open PadicHodge Matrix BreuilKisin PeriodModule.SemistableToCrystallineMap PeriodModule.WedgeCrystallineVector

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace EigenperiodVector
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem period_vector_eigen (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] {H' : Subgroup (Γ p)} {N i g : ℕ} {kσ : Sg E → ℕ}
    (ρ : Γ p → GL (Fin N) (OE E)) (η₀ : Γ p → (OE E)ˣ) (x : Sub N i → BmaxPlusWithCoefficients p (OE E))
    (hper : Per H' (twistedExteriorPower₂ i (fun h => (ρ h).val) η₀) (AlgHom.id ℤ_[p] (OE E)) g kσ x) (hx : x ≠ 0) :
    ∃ (v : Sub N i → BstTensorQpBar p) (τ : BstTensorQpBar p) (κ : Γ p → BstTensorQpBar p), v ≠ 0 ∧ (∀ s, v s ≠ 0 → x s ≠ 0) ∧ IsUnit τ ∧
      (∀ h, algClosureTensorMap (σS h) τ = κ h * τ) ∧ (∀ F, (algClosureTensorMap φS ^ F) τ = (p : BstTensorQpBar p) ^ F * τ) ∧
      (∀ F s, (algClosureTensorMap φS ^ F) (v s) = (p : BstTensorQpBar p) ^ (F * g) * v s) ∧
      ∀ h ∈ H', ∀ s, ((cmp i (toL ρ h).val).map (algebraMap (Qp p) (BstTensorQpBar p)) *ᵥ fun t => algClosureTensorMap (σS h) (v t)) s =
        algebraMap (Qp p) (BstTensorQpBar p) ((η₀ h : OE E) : Qp p) * κ h ^ g * v s := by
  obtain ⟨G, a1, a2, a3, a4, ginj⟩ := IntegralDualBasis.ex_G E
  set Φ : BmaxPlusWithCoefficients p (OE E) →+* BstTensorQpBar p := (inCris (p := p) : EichlerShimuraIwahori.BQ p →+* BstTensorQpBar p).comp G with hΦ
  have Φinj : Function.Injective Φ := inCris_injective.comp ginj
  have Φσ : ∀ h z, Φ ((mσ _ h).B z) = algClosureTensorMap (σS h) (Φ z) := fun h z => by
    simp only [hΦ, RingHom.comp_apply, a3]
    exact inCris_galois h (G z)
  have Φφ : ∀ z, Φ ((mφ p _).B z) = algClosureTensorMap φS (Φ z) := fun z => by
    simp only [hΦ, RingHom.comp_apply, a4]
    exact inCris_frobenius (G z)
  have Φa : ∀ a : OE E, Φ (aB (OE E) a) = algebraMap (Qp p) (BstTensorQpBar p) (a : Qp p) := fun a => by
    simp only [hΦ, RingHom.comp_apply]
    change inCris (G (rB p _ (aR p _ a))) = _
    rw [a1, AlgHom.commutes]
  have it : ∀ (y : BstTensorQpBar p) (k : ℕ), algClosureTensorMap φS y = (p : BstTensorQpBar p) ^ k * y → ∀ F,
      (algClosureTensorMap φS ^ F) y = (p : BstTensorQpBar p) ^ (F * k) * y := by
    intro y k hy F
    induction F with
    | zero => simp
    | succ F ih => rw [pow_succ', AlgHom.mul_apply, ih, map_mul, map_pow, map_natCast, hy]; ring
  refine ⟨fun s => Φ (x s), Φ (tB p _), fun h => Φ (W.zB p _ (chi h)), fun hv => hx (funext fun s =>
    Φinj (by rw [Pi.zero_apply, map_zero]; exact congrFun hv s)), fun s hs h0 => hs (by show Φ (x s) = 0; rw [h0, map_zero]),
    a2.map inCris, fun h => ?_, fun F => ?_, fun F s => ?_, fun h hh s => ?_⟩
  · rw [← Φσ, W.σ_t, map_mul]
  · have := it (Φ (tB p _)) 1 (by rw [← Φφ, t_phi, map_mul, map_natCast, pow_one])
    rw [this, mul_one]
  · exact it _ g (by rw [← Φφ]; change Φ (fB (OE E) (x s)) = _; rw [hper.1 s, map_mul, map_pow, map_natCast]) F
  · have e := congrArg Φ (congrFun (hper.2.1 h hh) s)
    have ecmp : ∀ s t, (((cmp i (ρ h).val s t : OE E)) : Qp p) = cmp i (toL ρ h).val s t := fun s t => by
      have := CompoundMinorVanishing.cmp_map (i := i) (OE E).val.toRingHom (ρ h).val
      exact (congrFun (congrFun this s) t).symm
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      map_pow, twistedExteriorPower₂, Matrix.smul_apply, Φa, ecmp] at e
    have hu : algebraMap (Qp p) (BstTensorQpBar p) ((η₀ h : OE E) : Qp p) *
        algebraMap (Qp p) (BstTensorQpBar p) ((((η₀ h)⁻¹ : (OE E)ˣ) : OE E) : Qp p) = 1 := by
      rw [← map_mul, ← map_one (algebraMap (Qp p) (BstTensorQpBar p))]
      congr 1
      exact congrArg (fun z : OE E => (z : Qp p)) (Units.mul_inv (η₀ h))
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, ← Φσ]
    rw [mul_assoc, ← e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    change _ = _ * (_ * _ * Φ (gB (OE E) h (x t)))
    rw [← mul_assoc, ← mul_assoc, hu, one_mul]

end
end EigenperiodVector
end PeriodModule
end
