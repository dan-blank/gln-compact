import Functoriality.SmallRank.PadicGroups.Iwahori.OrderFiltration
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.PadicGroups.Iwahori.Decomposition
import Mathlib
import Functoriality.SmallRank.Statements.CuspForms.Defs
section
open scoped Topology ENNReal ComplexConjugate Classical
open NumberField MeasureTheory Filter Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture.SimpleSupercuspidalPlace
open SymplecticTransfer SimpleTraceFormula SimpleTraceFormula.SimpleSupercuspidal
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
theorem setup (hn : 0 < n) : ∃ (r : ℝ) (V : Val (Fv F v) n r), r ^ n = qv v := by
  obtain ⟨r, hr, hq⟩ : ∃ r : ℝ, 1 < r ∧ r ^ n = qv v :=
    ⟨qv v ^ (n⁻¹ : ℝ), Real.one_lt_rpow (one_lt_residueCard₇ v) (by positivity), Real.rpow_inv_natCast_pow (residueCard_pos₃ v).le hn.ne'⟩
  exact ⟨r, ⟨hr, hn, fun x hx => by
    obtain ⟨e, he⟩ := exists_norm_zpow hx
    exact ⟨e, by rw [he, ← hq, _root_.zpow_mul, zpow_natCast]⟩⟩, hq⟩
theorem unif_r {r : ℝ} (V : Val (Fv F v) n r) (hq : r ^ n = qv v) : ‖(unif v).val‖ = r ^ (-(n : ℤ)) := by
  rw [norm_unif, ← hq, _root_.zpow_neg, zpow_natCast]
theorem ex_t (hn : 0 < n) {r : ℝ} [V : Val (Fv F v) n r] (hq : r ^ n = qv v) (D : Dat (Fv F v) n r) :
    ∃ t : SimpleSupercuspidalType v n, t.J = J (Fv F v) n r ∧ t.χ = D.χ := by
  have hϖ := unif_r V hq
  obtain ⟨-, -, i1, i2⟩ := iwahoriBruhat F v n (unif v) (norm_unif v)
  have iw : ∀ a ∈ AutomorphicRepresentationsGL.Iw v n, B r 0 a.val := fun a ha => B.mem_iwahoriOrder_of_norm (mem_integralGLSubgroup.1 ((i1 a).1 ha).1).1 ((i1 a).1 ha).2
  have iw' : ∀ a ∈ AutomorphicRepresentationsGL.Iw v n, a ∈ I (Fv F v) n r := fun a ha => ⟨iw a ha, iw _ (inv_mem ha)⟩
  have c2 : ∀ {a : M (Fv F v) n}, Cong v 2 a → B r 2 (a - 1) := fun h i j => (h i j).trans (by
    rw [← hq, ← inv_pow, ← pow_mul, inv_pow, ← zpow_natCast, ← _root_.zpow_neg, rle (V := V)]; push_cast; omega)
  have c0 : ∀ {a : M (Fv F v) n}, Cong v 2 a → B r 0 a := fun h => by
    simpa using ((c2 h).mono (m' := 0) (by omega)).add B.one
  have op : IsOpen (J (Fv F v) n r : Set (GLv (Fin n) v)) :=
    Subgroup.isOpen_mono (H₁ := PrincipalCongruenceSubgroupGL v (Fin n) 2) (fun a ha => ⟨⟨c0 ha.1, c0 ha.2⟩, 1, by simp, by simpa using (c2 ha.1).mono (by omega)⟩)
      (principalCongruenceSubgroupGL_open (v := v) (ι := Fin n) 2)
  have le : J (Fv F v) n r ≤ IntegralGLSubgroup v (Fin n) := fun a ha => mem_integralGLSubgroup.2 ⟨ha.1.1.int, ha.1.2.int⟩
  obtain ⟨z, z1, z2⟩ := D.pow
  refine ⟨⟨J _ n r, D.χ, D.g, op, integralGLSubgroup_compact.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ op) le, D.chi_mul, ?_, le,
    fun u hu => ⟨⟨B.diag fun _ => by simp [hu], B.diag fun _ => by simp [hu]⟩, u, hu, ?_⟩, D.nrm, ?_, ⟨z, z2⟩, fun c hc x => ?_,
    D.irreducible_charpoly_zpow_mul_of_isCoprime, fun x hx => ?_⟩, rfl, rfl⟩
  · filter_upwards [(principalCongruenceSubgroupGL_open (v := v) (ι := Fin n) 2).mem_nhds (one_mem _)] with a ha
    rw [D.chi_one ((c2 ha.1).mono (by omega)), D.L_two (c2 ha.1)]
  · simpa [smul_one_eq_diagonal] using B.zero
  · have := congrArg (fun x : GLv (Fin n) v => ‖x.val.det‖) z2
    simp only [Units.val_pow_eq_pow_val, det_pow, norm_pow, GeneralLinearGroup.coe_scalar, scalar_apply, det_diagonal,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    rw [(pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hn.ne').1 this, z1, ← hϖ, norm_unif]
  · obtain ⟨u, μ, κ, hκ, hu, e⟩ := iwasawa_GL x⁻¹
    have hp : Up (u * tμ n v μ).val := fun s t h => by
      rw [Units.val_mul, show (tμ n v μ).val = diagonal _ from rfl, mul_diagonal, hu s t h.le, one_apply_ne h.ne', zero_mul]
    have hp' : Up ((u * tμ n v μ)⁻¹).val := by
      have := (u * tμ n v μ).invertible
      rw [coe_units_inv]
      exact fun s t h => blockTriangular_inv_of_blockTriangular (b := id) (fun s t h => hp s t h) h
    have e' : x * (u * tμ n v μ) = κ⁻¹ := by rw [← inv_inv x, e]; group
    obtain ⟨a, ha, b, hb, w, m, hm⟩ := i2 (x * (u * tμ n v μ))
    have hK : a * (x * (u * tμ n v μ)) * b ∈ IntegralGLSubgroup v (Fin n) :=
      mul_mem (mul_mem ((i1 a).1 ha).1 (e' ▸ inv_mem hκ)) ((i1 b).1 hb).1
    obtain ⟨y, h, h1⟩ := D.cusp hc hp hp' (iw' a ha) (iw' b hb) hm (mem_integralGLSubgroup.1 hK).1 (mem_integralGLSubgroup.1 hK).2
    refine ⟨_, mem_unipotentRadicalGL.2 fun s t l => ?_, h1⟩
    change (1 + y) s t = _
    rw [Matrix.add_apply, h s t, add_zero]
    rintro ⟨l1, l2⟩
    simp [l1, l2.not_ge] at l
  · obtain ⟨a, ha, b, hb, w, m, hm⟩ := i2 x
    exact D.int (iw' a ha) (iw' b hb) hm hx
theorem psi_congr {r : ℝ} (D : Dat (Fv F v) n r) {a b : Fv F v} (h : ‖a - b‖ < 1) : D.ψ a = D.ψ b := by
  rw [← sub_add_cancel a b, D.add, D.triv _ h, one_mul]
theorem sum_zero {r : ℝ} (D : Dat (Fv F v) n r) {R : Finset (Fv F v)} (r1 : ∀ r ∈ R, ‖r‖ ≤ 1)
    (r2 : ∀ r ∈ R, ∀ r' ∈ R, ‖r - r'‖ < 1 → r = r') (r3 : ∀ x, ‖x‖ ≤ 1 → ∃ r ∈ R, ‖x - r‖ < 1)
    {x : Fv F v} (hx1 : ‖x‖ ≤ 1) (hx2 : D.ψ x ≠ 1) {y : Fv F v} (hy : ‖y‖ = 1) : ∑ r ∈ R, D.ψ (r * y) = 0 := by
  have y0 : y ≠ 0 := norm_ne_zero_iff.1 (by rw [hy]; exact one_ne_zero)
  set w := x * y⁻¹
  have hw : ‖w‖ ≤ 1 := by rw [norm_mul, norm_inv, hy]; simpa using hx1
  let σ : Fv F v → Fv F v := fun a => if h : ‖a + w‖ ≤ 1 then (r3 _ h).choose else 0
  have hσ : ∀ a ∈ R, σ a ∈ R ∧ ‖a + w - σ a‖ < 1 := fun a ha => by
    have h : ‖a + w‖ ≤ 1 := norm_add_le_of_le_local (r1 a ha) hw
    simp only [σ, dif_pos h]; exact (r3 _ h).choose_spec
  have inj : Set.InjOn σ R := fun a ha b hb e => r2 a ha b hb (by
    have l := (hσ a ha).2; have l' := (hσ b hb).2
    rw [show a - b = (a + w - σ a) - (b + w - σ b) by rw [e]; ring, sub_eq_add_neg]
    exact norm_add_lt_of_lt_local l (by rwa [norm_neg]))
  have im : R.image σ = R := Finset.eq_of_subset_of_card_le (fun a ha => by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha; exact (hσ b hb).1) (Finset.card_image_of_injOn inj).ge
  have key : ∑ r ∈ R, D.ψ (r * y) = (∑ r ∈ R, D.ψ (r * y)) * D.ψ x := by
    conv_lhs => rw [← im]
    rw [Finset.sum_image inj, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [psi_congr D (b := (a + w) * y) (by
      rw [← sub_mul, norm_mul, hy, mul_one, norm_sub_rev]; exact (hσ a ha).2), ← D.add]
    congr 1; simp only [w]; field_simp
  have : (∑ r ∈ R, D.ψ (r * y)) * (1 - D.ψ x) = 0 := by rw [mul_sub, mul_one, ← key, sub_self]
  exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 (Ne.symm hx2))
theorem exists_units_characterSum_eq_neg_one {r : ℝ} (D : Dat (Fv F v) n r) (hn : 2 ≤ n) : ∃ U : Finset (Fv F v)ˣ, (∀ u ∈ U, ‖u.val‖ = 1) ∧
    ∀ y : Fv F v, ‖y‖ = 1 → ∑ u ∈ U, D.ψ (u.val * y) = -1 := by
  obtain ⟨R, -, r1, r2, r3⟩ := exists_reps v
  obtain ⟨x, hx1, hx2⟩ := D.nt ⟨0, by omega⟩ (fun h => by
    have := D.hσ ⟨0, by omega⟩
    rw [h, zero_add, Nat.mod_eq_of_lt (by omega)] at this
    simp at this)
  obtain ⟨r₀, hr₀, h₀⟩ := r3 0 (by simp)
  rw [zero_sub, norm_neg] at h₀
  have hR : ∀ a ∈ R.erase r₀, ‖a‖ = 1 := fun a ha => by
    obtain ⟨ne, ha⟩ := Finset.mem_erase.1 ha
    refine le_antisymm (r1 a ha) (not_lt.1 fun l => ne (r2 a ha r₀ hr₀ ?_))
    rw [sub_eq_add_neg]; exact norm_add_lt_of_lt_local l (by rwa [norm_neg])
  let φ : Fv F v → (Fv F v)ˣ := fun a => if h : a = 0 then 1 else Units.mk0 a h
  have hφ : ∀ a ∈ R.erase r₀, (φ a).val = a := fun a ha => by
    have : a ≠ 0 := fun e => by simpa [e] using hR a ha
    simp [φ, this]
  refine ⟨(R.erase r₀).image φ, ?_, fun y hy => ?_⟩
  · simp only [Finset.mem_image]; rintro _ ⟨a, ha, rfl⟩; rw [hφ a ha]; exact hR a ha
  · rw [Finset.sum_image (fun a ha b hb e => by rw [← hφ a ha, ← hφ b hb, e])]
    rw [Finset.sum_congr rfl fun a ha => by rw [hφ a ha]]
    have := Finset.add_sum_erase R (fun r => D.ψ (r * y)) hr₀
    rw [sum_zero D r1 r2 r3 hx1 hx2 hy, D.triv (r₀ * y) (by rw [norm_mul, hy, mul_one]; exact h₀)] at this
    linear_combination this
end DedekindConjecture.SimpleSupercuspidalPlace
end
end
section
open Matrix Polynomial
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder
noncomputable section
namespace DedekindConjecture.ArchimedeanRootsGram
variable {n : ℕ}
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
end DedekindConjecture.ArchimedeanRootsGram
end
end
section
open NumberField Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture
abbrev RealGeneralLinearGroup (n : ℕ) := GL (Fin n) ℝ
section defs
variable {n : ℕ}
def cyc {A : Type} [CommRing A] (g : Matrix (Fin n) (Fin n) A) (ξ : Fin n → A) : Matrix (Fin n) (Fin n) A :=
  of fun i => ξ ᵥ* g ^ i.val
def Sep (P : ℝ[X]) : Prop := P.Separable ∧ ∀ z ∈ P.aroots ℂ, ∀ z' ∈ P.aroots ℂ, ‖z‖ = ‖z'‖ → z' = z ∨ z' = conj z
end defs
end DedekindConjecture
end
end
section
open Matrix MeasureTheory Topology Filter Set
open scoped ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture
namespace archb
section mat
variable {n : ℕ}
abbrev MM (n : ℕ) := Fin n → Fin n → ℝ
def vl (g : RealGeneralLinearGroup n) : MM n := fun i j => g.val i j
theorem val_emb : IsEmbedding (Units.val : RealGeneralLinearGroup n → Matrix (Fin n) (Fin n) ℝ) :=
  Units.isEmbedding_val_mk' (f := Inv.inv) (fun A hA => (continuousAt_matrix_inv A (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ((isUnit_iff_isUnit_det A).1 hA).ne_zero)).continuousWithinAt) fun u => by simp
theorem isEmbedding_realGL_entries : IsEmbedding (vl : RealGeneralLinearGroup n → MM n) := val_emb
theorem det_cont : Continuous fun m : MM n => (of m).det :=
  (continuous_id.matrix_det : Continuous fun m : Matrix (Fin n) (Fin n) ℝ => m.det)
theorem det_open : IsOpen {m : MM n | (of m).det ≠ 0} := isOpen_ne_fun det_cont continuous_const
theorem range_vl_eq_det_ne_zero : Set.range (vl : RealGeneralLinearGroup n → MM n) = {m | (of m).det ≠ 0} := by
  ext m
  constructor
  · rintro ⟨g, rfl⟩
    exact ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  · intro h
    exact ⟨((isUnit_iff_isUnit_det (of m)).2 (isUnit_iff_ne_zero.2 h)).unit, rfl⟩
theorem isOpenEmbedding_vl : IsOpenEmbedding (vl : RealGeneralLinearGroup n → MM n) := ⟨isEmbedding_realGL_entries, by rw [range_vl_eq_det_ne_zero]; exact det_open⟩
instance : LocallyCompactSpace (RealGeneralLinearGroup n) := isOpenEmbedding_vl.locallyCompactSpace
instance : SecondCountableTopology (RealGeneralLinearGroup n) := isEmbedding_realGL_entries.isInducing.secondCountableTopology
end mat
end archb
end DedekindConjecture
end
end
section
open scoped Classical ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture.WhittakerBoundedFamilies
variable {n : ℕ} {ι V : Type} [AddCommGroup V] [Module ℂ V]
def Bd (ev : V →ₗ[ℂ] ι → (Fin n → ℝ) → ℂ) (F : (Fin n → ℝ) → ℝ) : Prop := ∀ v, ∃ C, 0 ≤ C ∧ ∀ a x, ‖ev v a x‖ ≤ C * F x
variable {E : Fin n → Fin n → Module.End ℂ V} {ev : V →ₗ[ℂ] ι → (Fin n → ℝ) → ℂ} {σ : ℝ}
theorem Bd.mono {F G} (h : Bd ev F) (hG : ∀ x, F x ≤ G x) : Bd ev G := fun v =>
  let ⟨C, c0, hC⟩ := h v; ⟨C, c0, fun a x => (hC a x).trans (mul_le_mul_of_nonneg_left (hG x) c0)⟩
end DedekindConjecture.WhittakerBoundedFamilies
end
end
section
open scoped Classical
open Matrix Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture.SimpleSupercuspidalPlace
section alg
variable {K : Type} [Field K] {n : ℕ}
def SuperdiagonalOnesMatrix (n : ℕ) : Matrix (Fin n) (Fin n) K := of fun i j => if (j : ℕ) = i + 1 then 1 else 0
def CompanionLastRowMatrix (n : ℕ) (P : K[X]) : Matrix (Fin n) (Fin n) K := of fun i j => if (i : ℕ) + 1 = n then -P.coeff j else 0
theorem cyc_row (A : Matrix (Fin n) (Fin n) K) (ξ : Fin n → K) (i j : Fin n) :
    (cyc A ξ * A) i j = (ξ ᵥ* A ^ ((i : ℕ) + 1)) j := by
  rw [pow_succ, ← vecMul_vecMul]; rfl
theorem pow_n (A : Matrix (Fin n) (Fin n) K) (P : K[X]) (hP : P.Monic) (hd : P.natDegree = n) (h0 : aeval A P = 0) :
    A ^ n = -∑ l : Fin n, P.coeff l • A ^ (l : ℕ) := by
  have h1 : P.coeff n = 1 := hd ▸ hP.coeff_natDegree
  rw [aeval_eq_sum_range' (n := n + 1) (by omega), Finset.sum_range_succ, h1, one_smul, Finset.sum_range] at h0
  exact eq_neg_of_add_eq_zero_right h0
theorem cyc_comp (A : Matrix (Fin n) (Fin n) K) (ξ : Fin n → K) (P : K[X]) (hP : P.Monic) (hd : P.natDegree = n)
    (h0 : aeval A P = 0) : (SuperdiagonalOnesMatrix n + CompanionLastRowMatrix n P) * cyc A ξ = cyc A ξ * A := by
  ext i j
  rw [cyc_row, mul_apply]
  by_cases hi : (i : ℕ) + 1 = n
  · have e1 : ∀ l : Fin n, (SuperdiagonalOnesMatrix n + CompanionLastRowMatrix n P : Matrix (Fin n) (Fin n) K) i l = -P.coeff l := fun l => by
      have := l.2
      simp only [SuperdiagonalOnesMatrix, CompanionLastRowMatrix, Matrix.add_apply, of_apply, hi, if_true]
      rw [if_neg (by omega), zero_add]
    simp only [e1, hi, pow_n A P hP hd h0, vecMul_neg, Pi.neg_apply, cyc, of_apply]
    simp [Matrix.vecMul_sum, Matrix.vecMul_smul, Finset.sum_apply, neg_mul, Finset.sum_neg_distrib]
  · have e1 : ∀ l : Fin n, (SuperdiagonalOnesMatrix n + CompanionLastRowMatrix n P : Matrix (Fin n) (Fin n) K) i l = if l = ⟨(i : ℕ) + 1, by omega⟩ then 1 else 0 := fun l => by
      simp only [SuperdiagonalOnesMatrix, CompanionLastRowMatrix, Matrix.add_apply, of_apply, hi, if_false, add_zero, Fin.ext_iff]
    simp only [e1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, cyc, of_apply]
theorem cyc_add_one (B : Matrix (Fin n) (Fin n) K) (ξ : Fin n → K) :
    cyc (B + 1) ξ = (of fun i j : Fin n => ((i : ℕ).choose j : K)) * cyc B ξ := by
  ext i j
  have e : (B + 1) ^ (i : ℕ) = ∑ m ∈ Finset.range n, ((i : ℕ).choose m : K) • B ^ m := by
    rw [(Commute.one_right B).add_pow]
    have t : ∀ m, B ^ m * 1 ^ ((i : ℕ) - m) * (((i : ℕ).choose m : ℕ) : Matrix (Fin n) (Fin n) K) =
        ((i : ℕ).choose m : K) • B ^ m := fun m => by
      rw [one_pow, mul_one, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul K]
    simp only [t]
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun m _ hm => ?_
    rw [Finset.mem_range] at hm
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul]
  rw [mul_apply]
  simp only [cyc, of_apply, e, Matrix.vecMul_sum, Matrix.vecMul_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_range]
theorem det_cyc (A : Matrix (Fin n) (Fin n) K) (ξ : Fin n → K) (h : (cyc A ξ).det ≠ 0) : (cyc (A - 1) ξ).det ≠ 0 := by
  have := cyc_add_one (A - 1) ξ
  rw [sub_add_cancel] at this
  rw [this, det_mul] at h
  exact right_ne_zero_of_mul h
def Pn (l : Fin n → K) : K[X] := ∏ i, (X - C (l i - 1))
theorem monic_Pn (l : Fin n → K) : (Pn l).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
theorem natDegree_Pn (l : Fin n → K) : (Pn l).natDegree = n := by
  rw [Pn, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
theorem aeval_sub_one_Pn_eq_zero (A : Matrix (Fin n) (Fin n) K) (l : Fin n → K) (h : A.charpoly = ∏ i, (X - C (l i))) :
    aeval (A - 1) (Pn l) = 0 := by
  have e : Pn l = (∏ i, (X - C (l i))).comp (X + 1) := by
    rw [Pn, Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [sub_comp, X_comp, C_comp, map_sub, map_one]; ring
  rw [e, aeval_comp, ← h]
  simpa using aeval_self_charpoly A
theorem comp_form (A : Matrix (Fin n) (Fin n) K) (ξ : Fin n → K) (l : Fin n → K) (h : A.charpoly = ∏ i, (X - C (l i))) :
    (SuperdiagonalOnesMatrix n + CompanionLastRowMatrix n (Pn l)) * cyc (A - 1) ξ = cyc (A - 1) ξ * (A - 1) :=
  cyc_comp _ ξ _ (monic_Pn l) (natDegree_Pn l) (aeval_sub_one_Pn_eq_zero A l h)
end alg
section bd
variable {k : Type} [NormedField k] [IsUltrametricDist k]
theorem coeff_le {ι : Type} (s : Finset ι) (a : ι → k) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (ha : ∀ i, ‖a i‖ ≤ ε) :
    ∀ j, ‖(∏ i ∈ s, (X - C (a i))).coeff j‖ ≤ ε ^ (s.card - j) := by
  induction s using Finset.induction_on with
  | empty => intro j; rcases j with _ | j <;> simp [coeff_one]
  | insert b s hb ih =>
    intro j
    rw [Finset.prod_insert hb, mul_comm, Finset.card_insert_of_notMem hb]
    set p := ∏ i ∈ s, (X - C (a i))
    have hp : ∀ m, ‖p.coeff (m + 1) * a b‖ ≤ ε ^ (s.card - m) := fun m => by
      rw [norm_mul]
      refine (mul_le_mul (ih (m + 1)) (ha b) (norm_nonneg _) (by positivity)).trans ?_
      by_cases c : m + 1 ≤ s.card
      · rw [← pow_succ, show s.card - (m + 1) + 1 = s.card - m by omega]
      · rw [show s.card - (m + 1) = 0 by omega, show s.card - m = 0 by omega]; simpa using h1
    rcases j with _ | m
    · rw [mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, mul_neg, norm_neg, norm_mul]
      refine (mul_le_mul (ih 0) (ha b) (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [← pow_succ]; simp
    · rw [coeff_mul_X_sub_C, sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((ih m).trans_eq (by congr 1; omega)) ?_)
      rw [norm_neg]; exact (hp m).trans_eq (by congr 1; omega)
end bd
end DedekindConjecture.SimpleSupercuspidalPlace
end
end
