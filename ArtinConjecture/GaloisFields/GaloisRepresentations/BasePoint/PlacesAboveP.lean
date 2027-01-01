import ArtinConjecture.GaloisFields.Statements.Families.DataSlopesBreaks
import Functoriality.SmallRank.NumberFields.Towers.SplitPrimes

set_option autoImplicit false
open scoped Classical Pointwise NumberField
open NumberField DworkFamily.St
open ArtinGalois.Data (LieOverSamePlace Over sqrtF I1 I2 I3)
open DworkFamily.M.KummerLagrangeResolvent
noncomputable section
namespace ArtinGaloisProofs.InducedHodgeTateWeightStep

theorem gal_iff {k : Fld} {g : AbsGaloisRat} : g ∈ Gal k ↔ ∀ x ∈ k, g x = x := by
  rw [Gal, IntermediateField.mem_fixingSubgroup_iff]

theorem gal_sup {A B : Fld} {g : AbsGaloisRat} : g ∈ Gal (A ⊔ B) ↔ g ∈ Gal A ∧ g ∈ Gal B := by
  rw [Gal, Gal, Gal, IntermediateField.fixingSubgroup_sup, Subgroup.mem_inf]

theorem gal_le {A B : Fld} (h : A ≤ B) : Gal B ≤ Gal A := fun g hg => gal_iff.2 fun x hx => gal_iff.1 hg x (h hx)

theorem sq_sq (a : ℚ) : ArtinGalois.Data.sq a ^ 2 = algebraMap ℚ Qb a :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ Qb a) two_pos)

theorem mem_gal_sqrtField_iff₃ {a : ℚ} {g : AbsGaloisRat} : g ∈ Gal (sqrtF a) ↔ g (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a := by
  refine ⟨fun h => gal_iff.1 h _ (IntermediateField.mem_adjoin_simple_self ℚ _), fun h => gal_iff.2 fun x hx => ?_⟩
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact h
  | algebraMap r => exact g.commutes r
  | add x y _ _ a b => rw [map_add, a, b]
  | inv x _ a => rw [map_inv₀, a]
  | mul x y _ _ a b => rw [map_mul, a, b]

theorem apply_sqrt_eq_or_eq_neg₂ (a : ℚ) (g : AbsGaloisRat) : g (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a ∨ g (ArtinGalois.Data.sq a) = -ArtinGalois.Data.sq a := by
  refine sq_eq_sq_iff_eq_or_eq_neg.1 ?_
  rw [← map_pow, sq_sq, AlgEquiv.commutes]

theorem cc_inv {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : c⁻¹ = c := by
  obtain ⟨φ, h⟩ := hc
  refine inv_eq_of_mul_eq_one_right (AlgEquiv.ext fun z => φ.injective ?_)
  simp [AlgEquiv.mul_apply, h]

theorem cc_pos {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) {a : ℚ} (ha : 0 < a) : c (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a := by
  obtain ⟨φ, h⟩ := hc
  refine (apply_sqrt_eq_or_eq_neg₂ a c).resolve_right fun e => ?_
  have h1 := h (ArtinGalois.Data.sq a)
  rw [e, map_neg] at h1
  have h2 : φ (ArtinGalois.Data.sq a) ^ 2 = (a : ℂ) := by rw [← map_pow, sq_sq, eq_ratCast, map_ratCast]
  have r := congrArg Complex.re h1
  rw [Complex.neg_re, Complex.star_def, Complex.conj_re] at r
  have h3 := congrArg Complex.re h2
  rw [pow_two, Complex.mul_re, Complex.ratCast_re] at h3
  have : (0:ℝ) < (a : ℝ) := by exact_mod_cast ha
  nlinarith [mul_self_nonneg (φ (ArtinGalois.Data.sq a)).im]

theorem cc_neg {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) {a : ℚ} (ha : a < 0) : c (ArtinGalois.Data.sq a) = -ArtinGalois.Data.sq a := by
  obtain ⟨φ, h⟩ := hc
  refine (apply_sqrt_eq_or_eq_neg₂ a c).resolve_left fun e => ?_
  have h1 := h (ArtinGalois.Data.sq a)
  rw [e] at h1
  have h2 : φ (ArtinGalois.Data.sq a) ^ 2 = (a : ℂ) := by rw [← map_pow, sq_sq, eq_ratCast, map_ratCast]
  have r := congrArg Complex.im h1
  rw [Complex.star_def, Complex.conj_im] at r
  have h3 := congrArg Complex.re h2
  rw [pow_two, Complex.mul_re, Complex.ratCast_re] at h3
  have : (a : ℝ) < 0 := by exact_mod_cast ha
  nlinarith [mul_self_nonneg (φ (ArtinGalois.Data.sq a)).re]

theorem exists_cc : ∃ c, RegularReciprocity.St.IsComplexConjugationElement c := by
  let φ : Qb →+* ℂ := (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom
  let ψ : Qb →ₐ[ℚ] ℂ := ((starRingEnd ℂ).comp φ).toRatAlgHom
  let φ' : Qb →ₐ[ℚ] ℂ := φ.toRatAlgHom
  letI := φ'.toRingHom.toAlgebra
  haveI : IsScalarTower ℚ Qb ℂ := IsScalarTower.of_algebraMap_eq fun x => (φ'.commutes x).symm
  let c : AbsGaloisRat := AlgEquiv.ofBijective (ψ.restrictNormal' Qb) (Algebra.IsAlgebraic.algHom_bijective _)
  exact ⟨c, φ, fun z => AlgHom.restrictNormal_commutes ψ Qb z⟩

theorem trans_F (F : Fld) [FiniteDimensional ℚ F] (P Q : Ideal Zb) [P.IsPrime] [Q.IsPrime] (h : LieOverSamePlace F P Q) :
    ∃ g ∈ Gal F, Q = g • P := by
  have : NumberField F := {}
  have : Algebra.IsInvariant (𝓞 F) Zb (Qb ≃ₐ[F] Qb) := ⟨fun b hb => by
    obtain ⟨a, ha⟩ := isInvariant_aux (F := F) (Ω := Qb) (𝓞 F) (b : Qb) b.2.tower_top (fun g => by
      exact congrArg (fun x : Zb => (x : Qb)) (hb g))
    exact ⟨a, RingOfIntegers.ext ha⟩⟩
  let _ : TopologicalSpace Zb := ⊥
  have : DiscreteTopology Zb := ⟨rfl⟩
  have : SMulCommClass (Qb ≃ₐ[F] Qb) (𝓞 F) Zb := ⟨fun g a b => RingOfIntegers.ext
    ((map_mul g _ _).trans (congrArg (· * _) (g.commutes (a : F))))⟩
  have : IsGalois F Qb := IsGalois.tower_top_of_isGalois ℚ F Qb
  have : ContinuousSMul (Qb ≃ₐ[F] Qb) Zb := ⟨by
    refine continuous_prod_of_discrete_right.2 (fun b => ?_)
    apply IsLocallyConstant.continuous
    rw [IsLocallyConstant.iff_exists_open]
    intro g₀
    refine ⟨(fun g => g₀⁻¹ * g) ⁻¹' (MulAction.stabilizer (Qb ≃ₐ[F] Qb) (b : Qb)),
      (stabilizer_isOpen_of_isIntegral (b : Qb)).preimage (continuous_const.mul continuous_id), by simp, ?_⟩
    intro g hg
    apply RingOfIntegers.ext
    have h1 : (g₀⁻¹ * g) (b : Qb) = b := hg
    show g (b : Qb) = g₀ (b : Qb)
    have := congrArg g₀ h1
    simpa using this⟩
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := 𝓞 F) (G := Qb ≃ₐ[F] Qb) P Q h
  exact ⟨g.restrictScalars ℚ, gal_iff.2 fun x hx => g.commutes ⟨x, hx⟩, hg⟩

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1}

end ArtinGaloisProofs.InducedHodgeTateWeightStep
