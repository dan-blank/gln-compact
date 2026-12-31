import Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.Eigenbasis
import Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.DeRhamCoefficients
import Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfCompleteness
import Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.PowerExpansions
import Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TateTheorem
import Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.ResiduesAndInertia
import Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamFamilies.HodgeTateOperations
import Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.Twist
section

open PadicHodge Ideal Filter Topology PhiModuleTheory.T.PeriodRingTopology PhiModuleTheory.T.ThetaCoordinates PhiModuleTheory.T.ThetaCoordinateSurjective PhiModuleTheory.T.QuotientBanachNorm PhiModuleTheory.T.UnitBallCompleteness
  PhiModuleTheory.T.QuotientGaloisAction PhiModuleTheory.T.PeriodTAssociated PhiModuleTheory.T.PeriodTCompleteness

namespace PhiModuleTheory.T.FixedFieldBoundedBasis
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem fix_bound (U : Subgroup (Γ p)) (hU : IsOpen (U : Set (Γ p))) :
    ∃ (d : ℕ) (b : Fin d → Qp p) (lam : Fin d → Qp p → ℚ_[p]) (C : ℝ), 0 < C ∧
      (∀ l, ∀ g ∈ U, g (b l) = b l) ∧
      ∀ a : Qp p, (∀ g ∈ U, g a = a) → (∀ l, ‖lam l a‖ ≤ C * ‖a‖) ∧ a = ∑ l, lam l a • b l := by
  classical
  let V : Submodule ℚ_[p] (Qp p) := Subalgebra.toSubmodule (IntermediateField.fixedField U).toSubalgebra
  have : FiniteDimensional ℚ_[p] V := fin_fixed U hU
  let b := Module.finBasis ℚ_[p] V
  have mem : ∀ a : Qp p, (∀ g ∈ U, g a = a) → a ∈ V := fun a h =>
    (IntermediateField.mem_fixedField_iff _ _).2 h
  let f : Fin (Module.finrank ℚ_[p] V) → V →L[ℚ_[p]] ℚ_[p] := fun l =>
    LinearMap.toContinuousLinearMap (b.coord l)
  refine ⟨Module.finrank ℚ_[p] V, fun l => (b l : Qp p),
    fun l a => if h : (∀ g ∈ U, g a = a) then b.coord l ⟨a, mem a h⟩ else 0,
    ∑ l, ‖f l‖ + 1, by positivity, fun l g hg => ?_, fun a ha => ⟨fun l => ?_, ?_⟩⟩
  · exact (IntermediateField.mem_fixedField_iff _ _).1 (b l).2 g hg
  · dsimp only
    rw [dif_pos ha]
    have h1 := (f l).le_opNorm ⟨a, mem a ha⟩
    have h2 : ‖f l‖ ≤ ∑ l, ‖f l‖ + 1 :=
      (Finset.single_le_sum (f := fun l => ‖f l‖) (fun l _ => (f l).opNorm_nonneg) (Finset.mem_univ l)).trans
        (le_add_of_nonneg_right zero_le_one)
    calc ‖b.coord l ⟨a, mem a ha⟩‖ = ‖f l ⟨a, mem a ha⟩‖ := rfl
      _ ≤ ‖f l‖ * ‖(⟨a, mem a ha⟩ : V)‖ := h1
      _ ≤ (∑ l, ‖f l‖ + 1) * ‖a‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  · have := congrArg Subtype.val (b.sum_repr ⟨a, mem a ha⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    conv_lhs => rw [← this]
    refine Finset.sum_congr rfl fun l _ => ?_
    dsimp only
    rw [dif_pos ha, Module.Basis.coord_apply]

end
end PhiModuleTheory.T.FixedFieldBoundedBasis
end
section

open PadicHodge Ideal Filter Topology PhiModuleTheory.T.PeriodRingTopology PhiModuleTheory.T.ThetaCoordinates PhiModuleTheory.T.ThetaCoordinateSurjective PhiModuleTheory.T.QuotientBanachNorm PhiModuleTheory.T.UnitBallCompleteness
  PhiModuleTheory.T.QuotientGaloisAction PhiModuleTheory.T.FixedFieldBoundedBasis

namespace PhiModuleTheory.T.SmallLiftsInCoordinates
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem normp : ‖(p : ℚ_[p])‖ = ‖(p : ℂ_[p])‖ := by
  simpa using (PadicComplex.norm_extends' (p := p) (p : ℚ_[p])).symm

theorem algebraMap_padicInt_mem_ideal_pow_of_norm_le (w : ℤ_[p]) (k : ℕ) (h : ‖(w : ℚ_[p])‖ ≤ ‖(p : ℂ_[p])‖ ^ k) :
    algebraMap ℤ_[p] (Ainf p) w ∈ J0 p ^ k := by
  have h1 : w ∈ span {(p : ℤ_[p]) ^ k} := (PadicInt.norm_le_pow_iff_mem_span_pow w k).1 (by
    rw [PadicInt.norm_def]
    refine h.trans (le_of_eq ?_)
    rw [← normp, Padic.norm_p, zpow_neg, zpow_natCast, inv_pow])
  obtain ⟨c, rfl⟩ := mem_span_singleton'.1 h1
  rw [map_mul, map_pow, map_natCast]
  exact mul_mem_left _ _ (pow_mem_pow p_J k)

theorem quotientCoord_theta_sum {hA : Coef p A} {d : ℕ} (f : Fin d → BdRPlusWithCoefficients p A) (i : CoordinateIndexSet hA) :
    crL (th hA (∑ l, f l)) i = ∑ l, crL (th hA (f l)) i := by
  rw [map_sum]
  exact (congrFun (map_sum (cL hA) _ _) i).trans (Finset.sum_apply _ _ _)

theorem lift_small (hA : Coef p A) (U : Subgroup (Γ p)) (hU : IsOpen (U : Set (Γ p))) :
    ∃ (d : ℕ) (b : Fin d → Qp p) (C' : ℕ), (∀ l, ∀ g ∈ U, g (b l) = b l) ∧
      ∀ x : Lam hA, Fxd (sgL hA) U x → ∀ m : ℕ, ‖x‖ ≤ ‖(p : ℂ_[p])‖ ^ (m + C') →
        ∃ α : Fin d → A, th hA (∑ l, jD p A (G.fD p (b l)) *
          ((p : BdRPlusWithCoefficients p A) ^ m * coeffAinfToBdRPlus p A (aR p A (α l)))) = x := by
  classical
  obtain ⟨d, b, lam, C, hC, hb, hlam⟩ := fix_bound U hU
  set ρ := ‖(p : ℂ_[p])‖ with hρ
  have hρ0 : 0 < ρ := norm_pos_iff.2 padicComplex_prime_ne_zero
  obtain ⟨C', hC'⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hC) (norm_p_lt (p := p))
  have hCC : C * ρ ^ C' ≤ 1 := by
    have := mul_lt_mul_of_pos_left hC' hC
    rw [mul_inv_cancel₀ hC.ne'] at this; exact this.le
  refine ⟨d, b, C', hb, fun x hxf m hm => ?_⟩
  have hfix : ∀ i, ∀ g ∈ U, σC g (crL x i) = crL x i := fun i g hg => by rw [← quotientCoord_quotientGaloisAction, hxf g hg]
  choose a hafix haeq using fun i => (tate (p := p) U hU (crL x i)).1 (hfix i)
  have hna : ∀ i, ‖a i‖ = ‖crL x i‖ := fun i => by rw [haeq, PadicComplex.norm_extends]
  set μ : Fin d → CoordinateIndexSet hA → ℚ_[p] := fun l i => lam l (a i) with hμdef
  have hμC : ∀ l i, ‖μ l i‖ ≤ C * ‖crL x i‖ := fun l i => by
    rw [← hna]; exact (hlam (a i) (hafix i)).1 l
  have hμ : ∀ l i, ‖μ l i‖ ≤ ρ ^ m := fun l i => by
    calc ‖μ l i‖ ≤ C * ‖crL x i‖ := hμC l i
      _ ≤ C * ρ ^ (m + C') := mul_le_mul_of_nonneg_left ((norm_quotientCoord_le_norm x i).trans hm) hC.le
      _ = ρ ^ m * (C * ρ ^ C') := by ring
      _ ≤ ρ ^ m * 1 := mul_le_mul_of_nonneg_left hCC (by positivity)
      _ = ρ ^ m := mul_one _
  have hw : ∀ l i, ‖((p : ℚ_[p]) ^ m)⁻¹ * μ l i‖ ≤ 1 := fun l i => by
    rw [norm_mul, norm_inv, norm_pow, normp, inv_mul_le_iff₀ (pow_pos hρ0 m), mul_one]
    exact hμ l i
  let w : Fin d → CoordinateIndexSet hA → ℤ_[p] := fun l i => ⟨_, hw l i⟩
  have hnull : ∀ l k, {i | algebraMap ℤ_[p] (Ainf p) (w l i) ∉ J0 p ^ k}.Finite := fun l k => by
    refine (finite_setOf_le_norm_quotientCoord x (ρ ^ (k + m) / C) (by positivity)).subset fun i hi => ?_
    by_contra hc
    apply hi
    apply algebraMap_padicInt_mem_ideal_pow_of_norm_le
    show ‖((p : ℚ_[p]) ^ m)⁻¹ * μ l i‖ ≤ ρ ^ k
    have h1 : ‖crL x i‖ < ρ ^ (k + m) / C := not_le.1 hc
    rw [norm_mul, norm_inv, norm_pow, normp, inv_mul_le_iff₀ (pow_pos hρ0 m)]
    calc ‖μ l i‖ ≤ C * ‖crL x i‖ := hμC l i
      _ ≤ C * (ρ ^ (k + m) / C) := mul_le_mul_of_nonneg_left h1.le hC.le
      _ = ρ ^ m * ρ ^ k := by field_simp; ring
  choose r hr using fun l => (hx hA).surj (fun i => algebraMap ℤ_[p] (Ainf p) (w l i)) (hnull l)
  choose α hα using fun l => ((hx hA).coef (r l)).1 fun i => ⟨w l i, by rw [hr l]⟩
  refine ⟨α, ext_of_quotientCoord fun i => ?_⟩
  have e1 : ∀ l, crL (th hA (jD p A (G.fD p (b l)) * ((p : BdRPlusWithCoefficients p A) ^ m * coeffAinfToBdRPlus p A (aR p A (α l))))) i =
      algebraMap ℚ_[p] ℂ_[p] (μ l i) * (b l : ℂ_[p]) := fun l => by
    have ep : (p : BdRPlusWithCoefficients p A) ^ m = jD p A ((p : BdRPlus p) ^ m) := by simp
    rw [quotientCoord_theta, ep, cr_jD_mul, cr_jD_mul, cr_rD_eq_tc_cx, ← hα l, hr l, G.thetaBdR_algClosureToBdRPlus]
    simp only [map_pow, map_natCast, tc_algebraMap_padicInt]
    show _ * (_ * algebraMap ℚ_[p] ℂ_[p] (((p : ℚ_[p]) ^ m)⁻¹ * μ l i)) = _
    rw [map_mul, map_inv₀, map_pow, map_natCast]
    have hp : (p : ℂ_[p]) ≠ 0 := padicComplex_prime_ne_zero
    field_simp
  have e2 : crL x i = ∑ l, algebraMap ℚ_[p] ℂ_[p] (μ l i) * (b l : ℂ_[p]) := by
    rw [haeq, PadicComplex.coe_eq]
    conv_lhs => rw [(hlam (a i) (hafix i)).2]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, ← PadicComplex.coe_eq]
  rw [quotientCoord_theta_sum, e2]
  exact Finset.sum_congr rfl fun l _ => e1 l

end
end PhiModuleTheory.T.SmallLiftsInCoordinates
end
section

open PadicHodge Ideal Filter Topology PhiModuleTheory.T.PeriodRingTopology PhiModuleTheory.T.ThetaCoordinates PhiModuleTheory.T.ThetaCoordinateSurjective PhiModuleTheory.T.QuotientBanachNorm PhiModuleTheory.T.UnitBallCompleteness
  PhiModuleTheory.T.QuotientGaloisAction PhiModuleTheory.T.PeriodTAssociated PhiModuleTheory.T.PeriodTCompleteness PhiModuleTheory.T.SmallLiftsInCoordinates

namespace PhiModuleTheory.T.AdditiveSectionConstruction
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

variable (A) in
def ju (g : Γ p) (n : ℤ) : BdRPlusWithCoefficients p A := jD p A (G.fD p ((epsL g ^ n : (Qp p)ˣ) : Qp p))
theorem ju_add_eq_mul (g : Γ p) (a b : ℤ) : ju A g (a + b) = ju A g a * ju A g b := by
  simp only [ju, zpow_add, Units.val_mul, map_mul]
theorem ju_zero_eq_one (g : Γ p) : ju A g 0 = 1 := by simp [ju]
theorem ju_one_eq_jD (g : Γ p) : ju A g 1 = jD p A (G.fD p (epsL g)) := by simp [ju]

theorem eig_zero (hA : Coef p A) (U : Subgroup (Γ p)) (hU : IsOpen (U : Set (Γ p))) (n : ℤ) (hn : n ≠ 0)
    (z : BdRPlusWithCoefficients p A) (h : ∀ g ∈ U, gD A g z = ju A g n * z) : th hA z = 0 := by
  refine ext_of_quotientCoord fun i => ?_
  rw [quotientCoord_zero]
  refine (tate (p := p) U hU (crL (th hA z) i)).2 n hn fun g hg => ?_
  rw [← quotientCoord_quotientGaloisAction, quotientGaloisAction_theta, h g hg, map_mul, ju, th_j, alg_def, quotientCoord_algebraMap_mul]

theorem uq (hA : Coef p A) (U : Subgroup (Γ p)) (hU : IsOpen (U : Set (Γ p))) (y : BdRPlusWithCoefficients p A)
    (hy : ∀ g ∈ U, gD A g y = y) (h0 : th hA y = 0) : y = 0 := by
  have key : ∀ k : ℕ, ∃ z, y = tA p A ^ k * z ∧ ∀ g ∈ U, gD A g z = ju A g (-(k : ℤ)) * z := by
    intro k
    induction k with
    | zero => exact ⟨y, by simp, fun g hg => by simp [ju_zero_eq_one, hy g hg]⟩
    | succ k ih =>
      obtain ⟨z, hz, hzg⟩ := ih
      have hz0 : th hA z = 0 := by
        rcases Nat.eq_zero_or_pos k with hk | hk
        · subst hk
          have : z = y := by rw [hz, pow_zero, one_mul]
          rw [this]; exact h0
        · exact eig_zero hA U hU _ (by omega) z hzg
      obtain ⟨z', hz'⟩ := th_t_eq_zero.1 hz0
      refine ⟨z', by rw [hz, hz', pow_succ, mul_assoc], fun g hg => ?_⟩
      have e1 : tA p A * (ju A g 1 * gD A g z') = tA p A * (ju A g (-(k : ℤ)) * z') := by
        have := hzg g hg
        rw [hz', map_mul, gD_tA_eq_mul, ← ju_one_eq_jD] at this
        linear_combination this
      have e3 : ju A g 1 * gD A g z' = ju A g (-(k : ℤ)) * z' :=
        sub_eq_zero.1 (eq_zero_of_t_mul_eq_zero hA _ (by rw [mul_sub, e1, sub_self]))
      calc gD A g z' = ju A g (-1) * (ju A g 1 * gD A g z') := by
            rw [← mul_assoc, ← ju_add_eq_mul, show (-1 : ℤ) + 1 = 0 by norm_num, ju_zero_eq_one, one_mul]
        _ = ju A g (-1) * (ju A g (-(k : ℤ)) * z') := by rw [e3]
        _ = ju A g (-((k + 1 : ℕ) : ℤ)) * z' := by
            rw [← mul_assoc, ← ju_add_eq_mul]; congr 2; push_cast; ring
  apply IsHausdorff.haus (isAdicComplete_span_period hA).toIsHausdorff y
  intro n
  obtain ⟨z, hz, -⟩ := key n
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, mem_span_singleton]
  exact ⟨z, hz⟩

theorem sum_fix {U : Subgroup (Γ p)} {d : ℕ} (b : Fin d → Qp p) (hb : ∀ l, ∀ g ∈ U, g (b l) = b l)
    (m : ℕ) (α : Fin d → A) (g : Γ p) (hg : g ∈ U) :
    gD A g (∑ l, jD p A (G.fD p (b l)) * ((p : BdRPlusWithCoefficients p A) ^ m * coeffAinfToBdRPlus p A (aR p A (α l)))) =
      ∑ l, jD p A (G.fD p (b l)) * ((p : BdRPlusWithCoefficients p A) ^ m * coeffAinfToBdRPlus p A (aR p A (α l))) := by
  simp only [map_sum, map_mul, map_pow, map_natCast, gD_jD_fD, gD_fixes_rD_aR, hb _ g hg]

theorem ex_lift (hA : Coef p A) (U : Subgroup (Γ p)) (hU : IsOpen (U : Set (Γ p))) (x : Lam hA)
    (hx : Fxd (sgL hA) U x) : ∃ y, th hA y = x ∧ ∀ g ∈ U, gD A g y = y := by
  obtain ⟨d, b, C', hb, hl⟩ := lift_small hA U hU
  set ρ := ‖(p : ℂ_[p])‖
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (show 0 < ρ ^ C' / (‖x‖ + 1) from div_pos (pow_pos (norm_pos_iff.2 padicComplex_prime_ne_zero) _) (by positivity))
    (norm_p_lt (p := p))
  have hn' : ρ ^ n * ‖x‖ ≤ ρ ^ C' := by
    rw [lt_div_iff₀ (by positivity)] at hn
    nlinarith [norm_nonneg x, pow_nonneg (norm_nonneg (p : ℂ_[p])) n]
  have hxn : Fxd (sgL hA) U ((p : Lam hA) ^ n * x) := fun g hg => by
    rw [map_mul, map_pow, map_natCast, hx g hg]
  obtain ⟨α, hα⟩ := hl _ hxn 0 (by rw [th_p, norm_smul, norm_pow, zero_add]; exact hn')
  have e : (↑(pu hA)⁻¹ : BdRPlusWithCoefficients p A) ^ n * (p : BdRPlusWithCoefficients p A) ^ n = 1 := by
    rw [← coe_primeUnit hA, ← mul_pow, Units.inv_mul, one_pow]
  refine ⟨(↑(pu hA)⁻¹ : BdRPlusWithCoefficients p A) ^ n * ∑ l, jD p A (G.fD p (b l)) *
      ((p : BdRPlusWithCoefficients p A) ^ 0 * coeffAinfToBdRPlus p A (aR p A (α l))), ?_, fun g hg => ?_⟩
  · rw [map_mul, hα, ← mul_assoc, ← map_natCast (th hA) p, ← map_pow, ← map_mul, e, map_one, one_mul]
  · rw [map_mul, sum_fix b hb 0 α g hg]
    congr 1
    have e' : gD A g ((↑(pu hA)⁻¹ : BdRPlusWithCoefficients p A) ^ n) * (p : BdRPlusWithCoefficients p A) ^ n = 1 := by
      rw [← map_natCast (gD A g), ← map_pow, ← map_mul, e, map_one]
    calc gD A g ((↑(pu hA)⁻¹ : BdRPlusWithCoefficients p A) ^ n)
        = gD A g ((↑(pu hA)⁻¹ : BdRPlusWithCoefficients p A) ^ n) * ((p : BdRPlusWithCoefficients p A) ^ n * (↑(pu hA)⁻¹ : BdRPlusWithCoefficients p A) ^ n) := by
          rw [mul_comm ((p : BdRPlusWithCoefficients p A) ^ n), e, mul_one]
      _ = (↑(pu hA)⁻¹ : BdRPlusWithCoefficients p A) ^ n := by rw [← mul_assoc, e', one_mul]

open Classical in
def ell (hA : Coef p A) (x : Lam hA) : BdRPlusWithCoefficients p A :=
  if h : ∃ y, th hA y = x ∧ Smooth (fun g => gD A g) y then h.choose else 0

theorem ell_eq (hA : Coef p A) (U : Subgroup (Γ p)) (hU : IsOpen (U : Set (Γ p))) (x : Lam hA)
    (y : BdRPlusWithCoefficients p A) (hy : th hA y = x) (hyf : ∀ g ∈ U, gD A g y = y) : ell hA x = y := by
  have hex : ∃ y, th hA y = x ∧ Smooth (fun g => gD A g) y := ⟨y, hy, U, hU, hyf⟩
  obtain ⟨h1, U', hU', h2⟩ := hex.choose_spec
  rw [ell, dif_pos hex]
  refine sub_eq_zero.1 (uq hA (U ⊓ U') (by rw [Subgroup.coe_inf]; exact hU.inter hU') _
    (fun g hg => ?_) (by rw [map_sub, h1, hy, sub_self]))
  rw [map_sub, hyf g hg.1]
  exact congrArg (· - y) (h2 g hg.2)

theorem ell_spec (hA : Coef p A) (U : Subgroup (Γ p)) (hU : IsOpen (U : Set (Γ p))) (x : Lam hA)
    (hx : Fxd (sgL hA) U x) : th hA (ell hA x) = x ∧ ∀ g ∈ U, gD A g (ell hA x) = ell hA x := by
  obtain ⟨y, hy, hyf⟩ := ex_lift hA U hU x hx
  rw [ell_eq hA U hU x y hy hyf]; exact ⟨hy, hyf⟩

theorem ell_sub (hA : Coef p A) (U : Subgroup (Γ p)) (hU : IsOpen (U : Set (Γ p))) (x x' : Lam hA)
    (hx : Fxd (sgL hA) U x) (hx' : Fxd (sgL hA) U x') : ell hA (x - x') = ell hA x - ell hA x' := by
  obtain ⟨a1, a2⟩ := ell_spec hA U hU x hx
  obtain ⟨b1, b2⟩ := ell_spec hA U hU x' hx'
  exact ell_eq hA U hU _ _ (by rw [map_sub, a1, b1]) fun g hg => by rw [map_sub, a2 g hg, b2 g hg]

end
end PhiModuleTheory.T.AdditiveSectionConstruction
end
section

open PadicHodge Ideal Filter Topology PhiModuleTheory.T.PeriodRingTopology PhiModuleTheory.T.ThetaCoordinates PhiModuleTheory.T.ThetaCoordinateSurjective PhiModuleTheory.T.QuotientBanachNorm PhiModuleTheory.T.UnitBallCompleteness
  PhiModuleTheory.T.QuotientGaloisAction PhiModuleTheory.T.PeriodTCompleteness PhiModuleTheory.T.SmallLiftsInCoordinates PhiModuleTheory.T.AdditiveSectionConstruction

namespace PhiModuleTheory.T.QuotientGaloisInvariants
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem small (hA : Coef p A) (U : Subgroup (Γ p)) (hU : IsOpen (U : Set (Γ p))) (κ m : ℕ) :
    ∃ M : ℕ, ∀ z : Lam hA, Fxd (sgL hA) U z → ‖z‖ ≤ ‖(p : ℂ_[p])‖ ^ M → IsSmallInDeRham p A κ m (ell hA z) := by
  obtain ⟨d, b, C', hb, hl⟩ := lift_small hA U hU
  choose c hcb using fun l => (hD hA).bdd κ (jD p A (G.fD p (b l)))
  refine ⟨m + ∑ l, c l + C', fun z hz hzn => ?_⟩
  obtain ⟨α, hα⟩ := hl z hz (m + ∑ l, c l) hzn
  rw [ell_eq hA U hU z _ hα (sum_fix b hb _ α)]
  refine mem_adicNhdSubgroup_iff.1 ((sg κ m).sum_mem fun l _ => mem_adicNhdSubgroup_iff.2 ?_)
  have hcl : c l ≤ ∑ l, c l := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
  obtain ⟨n, hn⟩ : ∃ n, ∑ l, c l = n + c l := ⟨_, (Nat.sub_add_cancel hcl).symm⟩
  have e : jD p A (G.fD p (b l)) * ((p : BdRPlusWithCoefficients p A) ^ (m + ∑ l, c l) * coeffAinfToBdRPlus p A (aR p A (α l))) =
      (p : BdRPlusWithCoefficients p A) ^ (m + n) * ((p : BdRPlusWithCoefficients p A) ^ c l * jD p A (G.fD p (b l)) * coeffAinfToBdRPlus p A (aR p A (α l))) := by
    rw [hn, ← add_assoc, pow_add]; ring
  rw [e]
  exact adicNhd_of_le le_rfl (by omega) (adicNhd_prime_pow_mul (adicNhd_mul_integral (by simpa using hcb l) _) (m + n))

theorem lc (hA : Coef p A) (U : Subgroup (Γ p)) (hU : IsOpen (U : Set (Γ p))) (f : Γ p → Lam hA)
    (S : Set (Γ p)) (hf : ∀ g ∈ S, Fxd (sgL hA) U (f g)) (hc : ContinuousOn f S) :
    letI := familyDeRhamRingTopology hA; ContinuousOn (fun g => ell hA (f g)) S := by
  letI := familyDeRhamRingTopology hA
  intro g hg
  refine (nhds_basis hA _).tendsto_right_iff.2 fun i _ => ?_
  obtain ⟨M, hM⟩ := small hA U hU i.1 i.2
  have h1 := Metric.tendsto_nhds.1 (hc g hg) (‖(p : ℂ_[p])‖ ^ M) (pow_pos (norm_pos_iff.2 padicComplex_prime_ne_zero) M)
  filter_upwards [h1, self_mem_nhdsWithin] with h hh hS
  show IsSmallInDeRham p A i.1 i.2 (ell hA (f h) - ell hA (f g))
  rw [← ell_sub hA U hU _ _ (hf h hS) (hf g hg)]
  refine hM _ (fun k hk => by rw [map_sub, hf h hS k hk, hf g hg k hk]) ?_
  rw [← dist_eq_norm]; exact hh.le

theorem exists_algebraMap_eq_of_forall_fixed (a : Qp p) (h : ∀ g : Γ p, g a = a) : ∃ q : ℚ_[p], algebraMap ℚ_[p] (Qp p) q = a := by
  have h1 : a ∈ IntermediateField.fixedField (⊤ : Subgroup (Γ p)) :=
    (IntermediateField.mem_fixedField_iff _ _).2 fun g _ => h g
  rw [← IntermediateField.fixingSubgroup_bot, InfiniteGalois.fixedField_fixingSubgroup] at h1
  exact IntermediateField.mem_bot.1 h1

theorem fix_top (hA : Coef p A) (y : Lam hA) (hy : Fxd (sgL hA) ⊤ y) :
    ∃ (k : ℕ) (a : A), (p : Lam hA) ^ k * y = th hA (coeffAinfToBdRPlus p A (aR p A a)) := by
  classical
  set ρ := ‖(p : ℂ_[p])‖
  have hρ0 : 0 < ρ := norm_pos_iff.2 padicComplex_prime_ne_zero
  have hfix : ∀ i, ∀ g ∈ (⊤ : Subgroup (Γ p)), σC g (crL y i) = crL y i := fun i g hg => by
    rw [← quotientCoord_quotientGaloisAction, hy g hg]
  choose a hafix haeq using fun i =>
    (tate (p := p) ⊤ (by rw [Subgroup.coe_top]; exact isOpen_univ) (crL y i)).1 (hfix i)
  choose q hq using fun i => exists_algebraMap_eq_of_forall_fixed (a i) fun g => hafix i g (Subgroup.mem_top g)
  have hc : ∀ i, crL y i = algebraMap ℚ_[p] ℂ_[p] (q i) := fun i => by
    rw [haeq, ← hq, PadicComplex.coe_eq, ← IsScalarTower.algebraMap_apply]
  have hnq : ∀ i, ‖q i‖ = ‖crL y i‖ := fun i => by rw [hc, norm_algebraMap']
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (‖y‖ + 1) by positivity) (norm_p_lt (p := p))
  have hk' : ρ ^ k * ‖y‖ ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hk
    nlinarith [norm_nonneg y, pow_nonneg (norm_nonneg (p : ℂ_[p])) k]
  have hw : ∀ i, ‖(p : ℚ_[p]) ^ k * q i‖ ≤ 1 := fun i => by
    rw [norm_mul, norm_pow, normp, hnq]
    exact (mul_le_mul_of_nonneg_left (norm_quotientCoord_le_norm y i) (by positivity)).trans hk'
  let w : CoordinateIndexSet hA → ℤ_[p] := fun i => ⟨_, hw i⟩
  obtain ⟨r, hr⟩ := (hx hA).surj (fun i => algebraMap ℤ_[p] (Ainf p) (w i)) fun n => by
    refine (finite_setOf_le_norm_quotientCoord y (ρ ^ n / ρ ^ k) (by positivity)).subset fun i hi => ?_
    by_contra hc'
    apply hi
    apply algebraMap_padicInt_mem_ideal_pow_of_norm_le
    show ‖(p : ℚ_[p]) ^ k * q i‖ ≤ ρ ^ n
    have h1 : ‖crL y i‖ < ρ ^ n / ρ ^ k := not_le.1 hc'
    rw [norm_mul, norm_pow, normp, hnq]
    rw [lt_div_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨α, hα⟩ := ((hx hA).coef r).1 fun i => ⟨w i, by rw [hr]⟩
  refine ⟨k, α, ext_of_quotientCoord fun i => ?_⟩
  rw [th_p, quotientCoord_smul, quotientCoord_theta, cr_rD_eq_tc_cx, ← hα, hr, tc_algebraMap_padicInt, hc]
  show _ = algebraMap ℚ_[p] ℂ_[p] ((p : ℚ_[p]) ^ k * q i)
  rw [map_mul, map_pow, map_natCast]

end
end PhiModuleTheory.T.QuotientGaloisInvariants
end
section

open PadicHodge PadicHodge.G Ideal PhiModuleTheory.T.QuotientBanachNorm PhiModuleTheory.T.UnitBallCompleteness
open scoped TensorProduct

namespace PhiModuleTheory.T.SpecializationEvaluation
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

def sg (δ : Γ p) : Sg E := ((δ⁻¹ : Γ p) : Qp p →ₐ[ℚ_[p]] Qp p).comp E.val

omit [FiniteDimensional ℚ_[p] E] in
theorem twistedEmbedding_apply₃ (δ : Γ p) (a : E) : sg δ a = δ⁻¹ (a : Qp p) := rfl

omit [FiniteDimensional ℚ_[p] E] in
theorem tmul_eq (a : OE E) (b : Ainf p) :
    algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E)) (a ⊗ₜ b) = aR p _ a * iR p _ b := by
  rw [aR, iR, RingHom.comp_apply, RingHom.comp_apply, ← map_mul]
  congr 1
  simp

theorem norm_R (δ : Γ p) (r : AinfWithCoefficients p (OE E)) : ‖thD p (piD (sg δ) (coeffAinfToBdRPlus p _ r))‖ ≤ 1 := by
  obtain ⟨t, rfl⟩ := (integersTensorAinf_to_completedAinf_bijective E).2 r
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [tmul_eq, map_mul, map_mul, deRhamProj_coeff, ← jD_aD_eq_rD_iR, deRhamProj_inclusion, map_mul, thetaBdR_algClosureToBdRPlus, thetaBdR_ainfToBdRPlus, norm_mul]
    refine mul_le_one₀ ?_ (norm_nonneg _) ((mem_padicComplexInt_iff_norm_le_one₃ _).1 (θ p b).2)
    rw [twistedEmbedding_apply₃, PadicComplex.norm_extends]
    show ‖δ⁻¹ (a : Qp p)‖ ≤ 1
    rw [norm_gal]; exact a.2.2
  | add u v hu hv =>
    rw [map_add, map_add, map_add, map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu hv)

variable (x : A →ₐ[ℤ_[p]] OE E) (δ : Γ p)

def ev : BdRPlusWithCoefficients p A →+* BdRPlus p := (piD (sg δ)).comp (xD x)

theorem ev_apply (y : BdRPlusWithCoefficients p A) : ev x δ y = piD (sg δ) (xD x y) := rfl
theorem pointEval_inclusion (b : BdRPlus p) : ev x δ (jD p A b) = b := by rw [ev_apply, xD_jD_eq_jD, deRhamProj_inclusion]
theorem pointEval_coefficient (a : A) : ev x δ (coeffAinfToBdRPlus p A (aR p A a)) = fD p (δ⁻¹ (x a : Qp p)) := by
  rw [ev_apply, xD_rD_eq_rD_mx, Mor.morphism_map_coeff, deRhamProj_coeff]; rfl
theorem ev_xi : ev x δ (xiD p A) = xiBdRPlus p := by rw [ev_apply, xD_xiD, deRhamProj_xi]
theorem pointEval_galoisAction (g : Γ p) (hg : ∀ a ∈ E, g (δ⁻¹ a) = δ⁻¹ a) (y : BdRPlusWithCoefficients p A) :
    ev x δ (gD A g y) = σDp g (ev x δ y) := by
  have hc : (g : Qp p →ₐ[ℚ_[p]] Qp p).comp (sg δ) = sg (E := E) δ :=
    AlgHom.ext fun a => by rw [AlgHom.comp_apply, twistedEmbedding_apply₃]; exact hg _ a.2
  have e := deRhamProj_galois g (sg (E := E) δ) (xD x y)
  rw [hc] at e
  rw [ev_apply, xD_gD_comm, e, ev_apply]
theorem norm_ev (r : AinfWithCoefficients p A) : ‖thD p (ev x δ (coeffAinfToBdRPlus p A r))‖ ≤ 1 := by
  rw [ev_apply, xD_rD_eq_rD_mx]; exact norm_R δ _

theorem ker_le : span {xiD p A} ≤ RingHom.ker ((thD p).comp (ev x δ)) := by
  rw [span_le, Set.singleton_subset_iff]
  show thD p (ev x δ (xiD p A)) = 0
  rw [ev_xi, thetaBdR_xi]

def eL (hA : Coef p A) : Lam hA →+* ℂ_[p] :=
  Ideal.Quotient.lift (span {xiD p A}) ((thD p).comp (ev x δ)) (ker_le x δ)

variable {hA : Coef p A}
theorem quotientPointEval_theta (y : BdRPlusWithCoefficients p A) : eL x δ hA (th hA y) = thD p (ev x δ y) := Ideal.Quotient.lift_mk _ _ _

theorem quotientPointEval_algebraMap (z : ℂ_[p]) : eL x δ hA (algebraMap ℂ_[p] (Lam hA) z) = z := by
  obtain ⟨b, rfl⟩ := G.thetaBdR_surjective (p := p) z
  rw [alg_def, algebraMap_theta_eq_theta_inclusion, quotientPointEval_theta, pointEval_inclusion]

theorem norm_quotientPointEval_le (y : Lam hA) : ‖eL x δ hA y‖ ≤ ‖y‖ := by
  obtain ⟨z, hz⟩ := exists_norm_eq_coordSupNorm y
  rw [norm_def]
  by_cases hz0 : z = 0
  · rw [hz0, norm_zero] at hz
    rw [eq_zero_of_nm_eq_zero hz.symm, map_zero, norm_zero]; exact coordSupNorm_nonneg _
  have hw : ‖z⁻¹ • y‖ ≤ 1 := by
    rw [norm_def, nm_smul, norm_inv, hz]
    by_cases hy : nm y = 0
    · rw [hy, mul_zero]; exact zero_le_one
    · rw [inv_mul_cancel₀ hy]
  obtain ⟨r, hr⟩ := ball hw
  have ey : y = algebraMap ℂ_[p] (Lam hA) z * th hA (coeffAinfToBdRPlus p A r) := by
    rw [← hr, ← Algebra.smul_def, smul_inv_smul₀ hz0]
  have e : eL x δ hA y = z * thD p (ev x δ (coeffAinfToBdRPlus p A r)) := by rw [ey, map_mul, quotientPointEval_algebraMap, quotientPointEval_theta]
  rw [e, norm_mul, hz]
  exact mul_le_of_le_one_right (coordSupNorm_nonneg y) (norm_ev x δ r)

end
end PhiModuleTheory.T.SpecializationEvaluation
end
section

open PadicHodge PhiModuleTheory.T.QuotientBanachNorm PhiModuleTheory.T.SpecializationEvaluation

namespace PhiModuleTheory.T
noncomputable section

theorem SpecializationPoints.points (p : ℕ) [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] (hA : Coef p A)
    (E : PadicCoeffField p) (x : A →ₐ[ℤ_[p]] OE E) (δ : Γ p) (hE : FiniteDimensional ℚ_[p] E) :
    ∃ (ev : BdRPlusWithCoefficients p A →+* BdRPlus p) (eL : Lam hA →+* ℂ_[p]), (∀ y, thD p (ev y) = eL (th hA y)) ∧
      (∀ b, ev (jD p A b) = b) ∧ (∀ a, ev (coeffAinfToBdRPlus p A (aR p A a)) = G.fD p (δ⁻¹ (x a))) ∧
      (∀ y, ‖eL y‖ ≤ ‖y‖) ∧ (∀ z : ℂ_[p], eL (algebraMap _ _ z) = z) ∧
      ∀ g : Γ p, (∀ a ∈ E, g (δ⁻¹ a) = δ⁻¹ a) → ∀ y, ev (gD A g y) = σDp g (ev y) := by
  have := hE
  exact ⟨SpecializationEvaluation.ev x δ, SpecializationEvaluation.eL x δ hA, fun y => (quotientPointEval_theta x δ y).symm, pointEval_inclusion x δ, pointEval_coefficient x δ,
    norm_quotientPointEval_le x δ, quotientPointEval_algebraMap x δ, fun g hg y => pointEval_galoisAction x δ g hg y⟩

end
end PhiModuleTheory.T
end
section

open PadicHodge PhiModuleTheory.T.PeriodRingTopology PhiModuleTheory.T.ThetaCoordinates PhiModuleTheory.T.QuotientBanachNorm PhiModuleTheory.T.UnitBallCompleteness PhiModuleTheory.T.QuotientGaloisAction PhiModuleTheory.T.PeriodTAssociated PhiModuleTheory.T.PeriodTCompleteness
  PhiModuleTheory.T.AdditiveSectionConstruction PhiModuleTheory.T.QuotientGaloisInvariants

namespace PhiModuleTheory.T
noncomputable section

namespace AdicThickeningExists
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem difd_of_coef (hA : Coef p A) : letI := familyDeRhamRingTopology hA; IsAdicThickening (BdRPlusWithCoefficients p A) (sgL hA) (gD A) (th hA)
    (jD p A (W.tD p)) ((jD p A).comp (G.fD p)) (ell hA) := by
  letI := familyDeRhamRingTopology hA
  exact
  { ring := isTopRing hA
    mul := gD_mul_apply
    one := gD_one_apply
    cont := gD_continuity hA
    surj := th_surj
    ker := fun _ => th_t_eq_zero
    nzd := eq_zero_of_t_mul_eq_zero hA
    cpl := isAdicComplete_span_period hA
    θτ := fun g y => (quotientGaloisAction_theta g y).symm
    τj := gD_jD_fD
    θj := th_j hA
    τt := gD_tA_eq_mul
    div := div hA
    sec := ell_spec hA
    uq := uq hA
    lc := lc hA }
end AdicThickeningExists

theorem familyRingsAndPointsExist_holds (p : ℕ) [Fact p.Prime] : FamilyRingsAndPointsExist p := by
  intro A _ _ hA
  exact ⟨Lam hA, inferInstance, inferInstance, inferInstance, inferInstance, familyDeRhamRingTopology hA, sgL hA, CoordinateIndexSet hA,
    cL hA, th hA, ell hA, isIsometricSemilinearAction_coefficients, isFixedOrthonormalBasis_coefficients, AdicThickeningExists.difd_of_coef hA, gD_fixes_rD_aR, fun _ => norm_theta_integral_le_one _, fix_top hA,
    rDa_cont hA, fun E x δ hE => SpecializationPoints.points p hA E x δ hE⟩

end
end PhiModuleTheory.T
end
section

open PadicHodge PhiModuleTheory.T.PeriodRingTopology PhiModuleTheory.T.ThetaCoordinates PhiModuleTheory.T.QuotientBanachNorm PhiModuleTheory.T.UnitBallCompleteness PhiModuleTheory.T.QuotientGaloisAction PhiModuleTheory.T.PeriodTAssociated PhiModuleTheory.T.PeriodTCompleteness
  PhiModuleTheory.T.AdditiveSectionConstruction PhiModuleTheory.T.QuotientGaloisInvariants

namespace PhiModuleTheory.T
theorem specB (p : ℕ) [Fact p.Prime] : FamilySpecializationWithUnitBall p := by
  intro A _ _ hA
  exact ⟨Lam hA, inferInstance, inferInstance, inferInstance, inferInstance, familyDeRhamRingTopology hA, sgL hA, CoordinateIndexSet hA,
    cL hA, th hA, ell hA, isIsometricSemilinearAction_coefficients, isFixedOrthonormalBasis_coefficients, AdicThickeningExists.difd_of_coef hA, gD_fixes_rD_aR,
    fun _ => ⟨ball, fun ⟨_, h⟩ => h ▸ norm_theta_integral_le_one _⟩, nhds_basis hA, fix_top hA,
    rDa_cont hA, fun E x δ hE => SpecializationPoints.points p hA E x δ hE⟩
end PhiModuleTheory.T
end
