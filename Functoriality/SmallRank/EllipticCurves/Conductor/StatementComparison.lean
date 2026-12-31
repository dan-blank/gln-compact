import Functoriality.SmallRank.Statements.EllipticCurves.ConductorFunctionalEquation
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ModularitySatoTateStatement
import Functoriality.SmallRank.EllipticCurves.HasseWeil.ReductionType
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.StatementComparison
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
import Functoriality.SmallRank.Assembly.RamanujanSelbergGL2.Main
import Functoriality.SmallRank.EllipticCurves.BadReduction.VariableChange
import Functoriality.SmallRank.EllipticCurves.Conductor.SatakeTransport
import Functoriality.SmallRank.LFunctions.LandauSiegelZeros.GlobalStatement
import Functoriality.SmallRank.ClassFieldTheory.Reciprocity.FirstInequality
import Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Defs
import Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
import Mathlib
import Functoriality.SmallRank.EllipticCurves.Conductor.NumberFieldRamificationGroups
import Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Functoriality.SmallRank.EllipticCurves.Conductor.WeilDeligneTrivialLFactor
import Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.SolubleExtension
import Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.AuxiliaryField
import Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.ConstantTraceCosets
import Functoriality.SmallRank.LFunctions.EpsilonFactors.DeligneTheorems
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.StatementComparison
import Functoriality.SmallRank.EllipticCurves.Conductor.RamificationQuotients
import Functoriality.SmallRank.EllipticCurves.Conductor.HeckeOperatorsAndLevels
import Functoriality.SmallRank.EllipticCurves.HasseWeil.Main
import Functoriality.SmallRank.EllipticCurves.Conductor.PotentiallyMultiplicative
import Functoriality.SmallRank.EllipticCurves.Conductor.Discriminant
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.SphericalVector
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.SmoothingAverages
import Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions
import Functoriality.SmallRank.AutomorphicForms.FieldTransport.NumberFieldModels
import Functoriality.SmallRank.EllipticCurves.Conductor.UnramifiedExponents
section
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
noncomputable section
namespace TotallyRealModularity.EllipticConductor

theorem chrOf : ChrOf := fun hE hR hQ hA x N χ hL hc hF =>
  let ⟨M, hM, ho⟩ := InertiaQuotientCharacters.CharacterConductorExponent.exists_ord hL hF
  InertiaQuotientCharacters.CharacterConductorExponent.artin_chQ_eq_cond hE hR hQ hA M hM x N χ hL hc hF ho

end TotallyRealModularity.EllipticConductor
end
end
section
              open scoped NumberField Classical nonZeroDivisors
open NumberField IsDedekindDomain CharactersWithLocalConditions WeilDeligneTheory
noncomputable section
namespace TotallyRealModularity.EllipticConductor.ConductorStatementComparison.MonogenicOrderConductor

theorem trace_int_of_dvd (x : Pt) {m : ℕ} (hm : x.v.asIdeal ^ m ∣ differentIdeal ℤ (𝓞 x.k)) {q : x.k}
    (h1 : ∀ w : HeightOneSpectrum (𝓞 x.k), w ≠ x.v → w.valuation x.k q ≤ 1)
    (h2 : x.v.valuation x.k q ≤ WithZero.exp (m : ℤ)) : ∃ n : ℤ, Algebra.trace ℚ x.k q = n := by
  have o0 : (1 : FractionalIdeal (𝓞 x.k)⁰ x.k) ≠ 0 := one_ne_zero
  have hq : q ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 x.k)⁰ x.k) := by
    have e := coeIdeal_differentIdeal ℤ ℚ x.k (𝓞 x.k)
    rw [← inv_inv (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 x.k)⁰ x.k)), ← e,
      FractionalIdeal.mem_inv_iff (by rw [e]; exact inv_ne_zero (FractionalIdeal.dual_ne_zero _ _ o0))]
    intro d hd
    obtain ⟨d, hd', rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hd
    have dm : d ∈ x.v.asIdeal ^ m := Ideal.dvd_iff_le.1 hm hd'
    have dv : x.v.intValuation d ≤ WithZero.exp (-(m : ℤ)) := by
      have := (x.v.intValuation_le_pow_iff_mem d m).2 dm
      simpa using this
    obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one x.k (q * algebraMap _ _ d) fun w => by
      rw [map_mul, HeightOneSpectrum.valuation_of_algebraMap]
      by_cases e : w = x.v
      · subst e
        calc x.v.valuation x.k q * x.v.intValuation d ≤ WithZero.exp (m : ℤ) * WithZero.exp (-(m : ℤ)) :=
              mul_le_mul' h2 dv
          _ = 1 := by rw [← WithZero.exp_add]; simp
      · exact mul_le_one' (h1 w e) (w.intValuation_le_one d)
    exact (FractionalIdeal.mem_one_iff _).2 ⟨a, ha⟩
  rw [FractionalIdeal.mem_dual o0] at hq
  obtain ⟨n, hn⟩ := hq 1 (FractionalIdeal.mem_one_iff _ |>.2 ⟨1, map_one _⟩)
  exact ⟨n, by rw [Algebra.traceForm_apply, mul_one] at hn; rw [← hn]; simp⟩

theorem le_nPsi_of_pow_dvd_differentIdeal₂ (x : Pt) {m : ℕ} (hm : x.v.asIdeal ^ m ∣ differentIdeal ℤ (𝓞 x.k)) :
    (m : ℤ) ≤ nPsi x (psi x) := by
  refine (F.trivial_iff_le_conductor x (F.psi_good x) m).1 fun y hy => ?_
  obtain ⟨q, hq⟩ := F.exists_ap (v := x.v) y
  rw [(F.psi_std x).eq hq]
  refine F.eT_eq_one.2 (trace_int_of_dvd x hm hq.2 ?_)
  rw [← F.val_alg]
  have e : algebraMap x.k (F.FinitePlaceCompletion x.v) q = y - (y - algebraMap x.k (F.FinitePlaceCompletion x.v) q) := by ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le hy (hq.1.trans ?_))
  rw [← WithZero.exp_zero, WithZero.exp_le_exp]; exact Int.natCast_nonneg m

theorem dvd_iff (x : Pt) (m : ℕ) :
    x.v.asIdeal ^ m ∣ differentIdeal ℤ (𝓞 x.k) ↔ (m : ℤ) ≤ nPsi x (psi x) := by
  refine ⟨le_nPsi_of_pow_dvd_differentIdeal₂ x, fun h => (pow_dvd_pow _ ?_).trans (CyclicBaseChange.L.TraceIntegralityDifferent.dvd_diff x)⟩
  have := CyclicBaseChange.L.TraceIntegralityDifferent.nPsi_psi_nonneg x
  unfold CyclicBaseChange.L.cψ; omega


section mono
variable {T L : Type} [Field T] [Field L] [NumberField T] [NumberField L] [Algebra T L]
variable (𝔓 : HeightOneSpectrum (𝓞 L)) (𝔮 : HeightOneSpectrum (𝓞 T)) [𝔓.asIdeal.LiesOver 𝔮.asIdeal]

theorem val_map (c : T) :
    𝔓.valuation L (algebraMap T L c) = 𝔮.valuation T c ^ 𝔮.asIdeal.ramificationIdx' 𝔓.asIdeal :=
  (HeightOneSpectrum.valuation_liesOver L 𝔮 𝔓 c).symm

theorem val_term {π : L} (hπ : 𝔓.valuation L π = WithZero.exp (-1)) {c : T} (hc : c ≠ 0) (m : ℕ) :
    𝔓.valuation L (algebraMap T L c * π ^ m) = WithZero.exp
      ((𝔮.asIdeal.ramificationIdx' 𝔓.asIdeal : ℤ) * WithZero.log (𝔮.valuation T c) - m) := by
  have h0 : 𝔮.valuation T c ≠ 0 := by simpa using hc
  obtain ⟨k, hk⟩ : ∃ k, 𝔮.valuation T c = WithZero.exp k := ⟨_, (WithZero.exp_log h0).symm⟩
  rw [hk, WithZero.log_exp, map_mul, map_pow, hπ, val_map 𝔓 𝔮, hk, ← WithZero.exp_nsmul,
    ← WithZero.exp_nsmul, ← WithZero.exp_add]
  congr 1; simp; ring

theorem coeff_le (hn : Module.finrank T L ≤ 𝔮.asIdeal.ramificationIdx' 𝔓.asIdeal) {π : L}
    (hπ : 𝔓.valuation L π = WithZero.exp (-1)) (pb : PowerBasis T L) (hg : pb.gen = π) {b : L}
    (hb : 𝔓.valuation L b ≤ 1) (i : Fin pb.dim) : 𝔮.valuation T (pb.basis.repr b i) ≤ 1 := by
  classical
  set e := 𝔮.asIdeal.ramificationIdx' 𝔓.asIdeal with he
  have hd : pb.dim ≤ e := pb.finrank ▸ hn
  set c := fun i => pb.basis.repr b i
  set t : Fin pb.dim → L := fun i => algebraMap T L (c i) * π ^ (i : ℕ) with ht
  have hsum : ∑ i, t i = b := by
    conv_rhs => rw [← pb.basis.sum_repr b]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pb.basis_eq_pow, hg, Algebra.smul_def]
  by_contra H
  push Not at H
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => 𝔓.valuation L (t i)) ⟨i, Finset.mem_univ i⟩
  have ci : c i ≠ 0 := fun e0 => by simp [c, e0] at H
  have ki : 0 < WithZero.log (𝔮.valuation T (c i)) := by
    have h0 : 𝔮.valuation T (c i) ≠ 0 := by simpa using ci
    have := WithZero.exp_log h0
    rw [← this, ← WithZero.exp_zero, WithZero.exp_lt_exp] at H
    exact H
  have big : 1 < 𝔓.valuation L (t j) := by
    refine lt_of_lt_of_le ?_ (hj i (Finset.mem_univ i))
    rw [ht, val_term 𝔓 𝔮 hπ ci, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    have := i.2
    nlinarith
  have cj : c j ≠ 0 := fun e0 => by simp [t, c, e0] at big
  have lt : ∀ i', i' ≠ j → 𝔓.valuation L (t i') < 𝔓.valuation L (t j) := fun i' hi' => by
    by_cases c0 : c i' = 0
    · simp only [t, c0, map_zero, zero_mul]; exact lt_of_le_of_lt zero_le (lt_trans zero_lt_one big)
    refine lt_of_le_of_ne (hj i' (Finset.mem_univ _)) fun eq => hi' ?_
    rw [ht, val_term 𝔓 𝔮 hπ c0, val_term 𝔓 𝔮 hπ cj, WithZero.exp_inj] at eq
    have dv : (e : ℤ) ∣ ((i' : ℕ) : ℤ) - (j : ℕ) :=
      ⟨WithZero.log (𝔮.valuation T (c i')) - WithZero.log (𝔮.valuation T (c j)), by linarith⟩
    have := Int.eq_zero_of_abs_lt_dvd dv (by
      rw [abs_lt]; constructor <;> omega)
    exact Fin.ext (by omega)
  have vb : 𝔓.valuation L b = 𝔓.valuation L (t j) := by
    rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    refine Valuation.map_add_eq_of_lt_left _ ?_
    exact Valuation.map_sum_lt _ (ne_of_gt (lt_trans zero_lt_one big)) fun i' hi' =>
      lt i' (Finset.ne_of_mem_erase hi')
  exact absurd (vb ▸ hb) (not_le.2 big)


theorem mul_mem_adjoin (hn : Module.finrank T L ≤ 𝔮.asIdeal.ramificationIdx' 𝔓.asIdeal) (π : 𝓞 L)
    (hπ : 𝔓.valuation L (π : L) = WithZero.exp (-1)) (hx : Algebra.adjoin T {(π : L)} = ⊤) (b : 𝓞 L) :
    ∃ s ∈ 𝔮.asIdeal.primeCompl, algebraMap (𝓞 T) (𝓞 L) s * b ∈ Algebra.adjoin (𝓞 T) {π} := by
  classical
  have hKx : IsIntegral T (π : L) := Algebra.IsIntegral.isIntegral _
  let pb := (Algebra.adjoin.powerBasis' hKx).map ((Subalgebra.equivOfEq _ _ hx).trans Subalgebra.topEquiv)
  have pbgen : pb.gen = (π : L) := by simp [pb]
  set c := fun i => pb.basis.repr (algebraMap (𝓞 L) L b) i
  have hc : ∀ i, 𝔮.valuation T (c i) ≤ 1 := fun i =>
    coeff_le 𝔓 𝔮 hn hπ pb pbgen (𝔓.valuation_le_one b) i
  choose n d hnd using fun i => HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer 𝔮 _ (hc i)
  refine ⟨((∏ i, d i : 𝔮.asIdeal.primeCompl) : 𝓞 T), (∏ i, d i).2, ?_⟩
  have hT : ∀ i, algebraMap (𝓞 T) T ((∏ j, d j : 𝔮.asIdeal.primeCompl) : 𝓞 T) * c i =
      algebraMap (𝓞 T) T ((∏ j ∈ Finset.univ.erase i, (d j : 𝓞 T)) * n i) := fun i => by
    rw [Submonoid.coe_finsetProd, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_mul, map_mul, ← hnd i]
    ring
  have hb : algebraMap (𝓞 L) L b = ∑ i, algebraMap T L (c i) * (π : L) ^ (i : ℕ) := by
    conv_lhs => rw [← pb.basis.sum_repr (algebraMap (𝓞 L) L b)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pb.basis_eq_pow, pbgen, Algebra.smul_def]
  have key : algebraMap (𝓞 T) (𝓞 L) ((∏ i, d i : 𝔮.asIdeal.primeCompl) : 𝓞 T) * b =
      ∑ i, algebraMap (𝓞 T) (𝓞 L) ((∏ j ∈ Finset.univ.erase i, (d j : 𝓞 T)) * n i) * π ^ (i : ℕ) := by
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    simp only [map_mul, map_sum, map_pow]
    rw [hb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [← IsScalarTower.algebraMap_apply (𝓞 T) (𝓞 L) L, IsScalarTower.algebraMap_apply (𝓞 T) T L]
    rw [← mul_assoc, ← map_mul, hT i, map_mul, map_mul]
  rw [key]
  refine Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ ?_ ?_
  · exact Subalgebra.algebraMap_mem _ _
  · exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton π)) _

theorem conductor_not_le (hn : Module.finrank T L ≤ 𝔮.asIdeal.ramificationIdx' 𝔓.asIdeal) (π : 𝓞 L)
    (hπ : 𝔓.valuation L (π : L) = WithZero.exp (-1)) (hx : Algebra.adjoin T {(π : L)} = ⊤) :
    ¬ conductor (𝓞 T) π ≤ 𝔓.asIdeal := by
  classical
  let β := RingOfIntegers.basis L
  choose s hs hm using fun j => mul_mem_adjoin 𝔓 𝔮 hn π hπ hx (β j)
  let S : 𝔮.asIdeal.primeCompl := ∏ j, ⟨s j, hs j⟩
  have hS : ∀ j, algebraMap (𝓞 T) (𝓞 L) (S : 𝓞 T) * β j ∈ Algebra.adjoin (𝓞 T) {π} := fun j => by
    have : (S : 𝓞 T) = (∏ k ∈ Finset.univ.erase j, s k) * s j := by
      rw [Submonoid.coe_finsetProd, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    rw [this, map_mul, mul_assoc]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (hm j)
  intro h
  have mem : algebraMap (𝓞 T) (𝓞 L) (S : 𝓞 T) ∈ conductor (𝓞 T) π := by
    rw [mem_conductor_iff]
    intro b
    rw [← β.sum_repr b, Finset.mul_sum]
    refine Subalgebra.sum_mem _ fun j _ => ?_
    rw [mul_smul_comm]
    exact Subalgebra.zsmul_mem _ (hS j) _
  have := h mem
  rw [← Ideal.mem_comap, ← Ideal.under_def, ← Ideal.over_def 𝔓.asIdeal 𝔮.asIdeal] at this
  exact S.2 this

end mono
end TotallyRealModularity.EllipticConductor.ConductorStatementComparison.MonogenicOrderConductor
end
end
section
open scoped NumberField
open NumberField IsDedekindDomain CharactersWithLocalConditions WeilDeligneTheory
noncomputable section
namespace TotallyRealModularity.EllipticConductor.ConductorStatementComparison.InertiaFieldRamification

def inField (K L : Fld) (P : Ideal Zb) : Fld := L ⊓ IntermediateField.fixedField (LocalInertiaGroup K P)

variable {K L : Fld} {P : Ideal Zb}

theorem mem_inField {a : Qb} : a ∈ inField K L P ↔ a ∈ L ∧ ∀ g ∈ LocalInertiaGroup K P, g a = a := by
  rw [inField, IntermediateField.mem_inf, IntermediateField.mem_fixedField_iff]

theorem inField_le : inField K L P ≤ L := inf_le_left

theorem le_inField (h : K ≤ L) : K ≤ inField K L P := fun a ha =>
  mem_inField.2 ⟨h ha, fun g hg => mem_Gal.1 (Subgroup.mem_inf.1 hg).2 a ha⟩

theorem inertia_le_gal_inField : LocalInertiaGroup K P ≤ Gal (inField K L P) := fun g hg =>
  mem_Gal.2 fun a ha => (mem_inField.1 ha).2 g hg

theorem inertia_inField (h : K ≤ L) : LocalInertiaGroup (inField K L P) P = LocalInertiaGroup K P :=
  le_antisymm (inf_le_inf_left _ (Gal_anti (le_inField h)))
    fun g hg => Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, inertia_le_gal_inField hg⟩

theorem galOver_inField (h : GalOver K L) : GalOver (inField K L P) L :=
  ⟨inField_le, fun g hg n hn => h.2 g (Gal_anti (le_inField h.1) hg) n hn⟩

instance fd_inField [FiniteDimensional ℚ L] : FiniteDimensional ℚ (inField K L P) :=
  FiniteDimensional.of_injective (IntermediateField.inclusion inField_le).toLinearMap
    fun _ _ e => (IntermediateField.inclusion inField_le).injective e

instance nf_inField [FiniteDimensional ℚ L] : NumberField (inField K L P) := NumberField.mk

theorem rho_ex [NumberField L] (h : GalOver K L) :
    letI := ClassFieldsTheory.I.alg (inField_le (K := K) (L := L) (P := P))
    IsGalois (inField K L P) L ∧ ∃ ρ : LocalInertiaGroup K P →* (L ≃ₐ[inField K L P] L), Function.Surjective ρ ∧
      (∀ g (a : L), (ρ g a : Qb) = (g : G) a) ∧ ∀ g, ρ g = 1 ↔ (g : G) ∈ Gal L := by
  letI := ClassFieldsTheory.I.alg (inField_le (K := K) (L := L) (P := P))
  obtain ⟨hG, r, -, rv, rk⟩ := ClassFieldsTheory.I.gal_res (galOver_inField (P := P) h)
  have : FiniteDimensional (inField K L P) L := Module.Finite.of_restrictScalars_finite ℚ _ L
  let ρ : LocalInertiaGroup K P →* (L ≃ₐ[inField K L P] L) := r.comp (Subgroup.inclusion inertia_le_gal_inField)
  refine ⟨hG, ρ, fun σ => ?_, fun g a => rv _ a, fun g => rk _⟩
  let H₀ := ρ.range
  have hb : IntermediateField.fixedField H₀ = ⊥ := by
    refine eq_bot_iff.2 fun y hy => ?_
    rw [IntermediateField.mem_fixedField_iff] at hy
    have m : (y : Qb) ∈ inField K L P := mem_inField.2 ⟨y.2, fun g hg => by
      have := hy (ρ ⟨g, hg⟩) ⟨_, rfl⟩
      have e : ((ρ ⟨g, hg⟩ y : L) : Qb) = g y := rv ⟨g, inertia_le_gal_inField hg⟩ y
      rw [this] at e; exact e.symm⟩
    exact IntermediateField.mem_bot.2 ⟨⟨y, m⟩, rfl⟩
  have : H₀ = ⊤ := by
    rw [← IntermediateField.fixingSubgroup_fixedField H₀, hb, IntermediateField.fixingSubgroup_bot]
  obtain ⟨g, hg⟩ := (this ▸ Subgroup.mem_top σ : σ ∈ H₀)
  exact ⟨g, hg⟩

theorem finrank_inField [NumberField L] (h : GalOver K L) :
    letI := ClassFieldsTheory.I.alg (inField_le (K := K) (L := L) (P := P))
    Module.finrank (inField K L P) L = (Gal L).relIndex (LocalInertiaGroup K P) := by
  letI := ClassFieldsTheory.I.alg (inField_le (K := K) (L := L) (P := P))
  obtain ⟨hG, ρ, rs, -, rk⟩ := rho_ex (P := P) h
  have : FiniteDimensional (inField K L P) L := Module.Finite.of_restrictScalars_finite ℚ _ L
  rw [← IsGalois.card_aut_eq_finrank, Subgroup.relIndex]
  have hk : ρ.ker = (Gal L).subgroupOf (LocalInertiaGroup K P) := Subgroup.ext fun g => rk g
  rw [← hk, Subgroup.index_ker, MonoidHom.range_eq_top.2 rs, Subgroup.card_top]

theorem ram_inField [NumberField K] [NumberField L] [P.IsMaximal] (h : GalOver K L) :
    (letI := ClassFieldsTheory.I.alg (inField_le (K := K) (L := L) (P := P));
      (P.under (𝓞 L)).ramificationIdx (𝓞 (inField K L P)) = (Gal L).relIndex (LocalInertiaGroup K P)) ∧
    (letI := ClassFieldsTheory.I.alg (le_inField (K := K) (L := L) (P := P) h.1);
      (P.under (𝓞 (inField K L P))).ramificationIdx (𝓞 K) = 1) := by
  constructor
  · letI := ClassFieldsTheory.I.alg (inField_le (K := K) (L := L) (P := P))
    have : IsScalarTower (inField K L P) L Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsGalois (inField K L P) L := (rho_ex (P := P) h).1
    have := (cards (inField K L P) L P).1
    rw [this, galoisFixingSubgroupOfAlgebra_eq_gal, galoisFixingSubgroupOfAlgebra_eq_gal, ← LocalInertiaGroup, inertia_inField h.1]
  · letI := ClassFieldsTheory.I.alg (le_inField (K := K) (L := L) (P := P) h.1)
    have : IsScalarTower K (inField K L P) Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
    rw [(dict K (inField K L P) P).1, galoisFixingSubgroupOfAlgebra_eq_gal, galoisFixingSubgroupOfAlgebra_eq_gal]
    exact inertia_le_gal_inField

end TotallyRealModularity.EllipticConductor.ConductorStatementComparison.InertiaFieldRamification
end
end
section
open scoped NumberField Classical
open NumberField IsDedekindDomain Polynomial
noncomputable section
namespace TotallyRealModularity.EllipticConductor.ConductorStatementComparison.DifferentExponentTower
section galois
variable {T L : Type} [Field T] [Field L] [NumberField T] [NumberField L] [Algebra T L] [IsGalois T L]

theorem adjoin_top {π : L} (hfix : ∀ σ : L ≃ₐ[T] L, σ π = π → σ = 1) : Algebra.adjoin T {π} = ⊤ := by
  have h1 : (IntermediateField.adjoin T {π}).fixingSubgroup = ⊥ := eq_bot_iff.2 fun σ hσ =>
    hfix σ (hσ ⟨π, IntermediateField.mem_adjoin_simple_self T π⟩)
  have h2 : IntermediateField.adjoin T {π} = ⊤ := by
    rw [← IsGalois.fixedField_fixingSubgroup (IntermediateField.adjoin T {π}), h1,
      IntermediateField.fixedField_bot]
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic π), h2,
    IntermediateField.top_toSubalgebra]

theorem map_minpoly {π : L} (hfix : ∀ σ : L ≃ₐ[T] L, σ π = π → σ = 1) :
    (minpoly T π).map (algebraMap T L) = ∏ σ : L ≃ₐ[T] L, (X - C (σ π)) := by
  classical
  have hinj : Function.Injective fun σ : L ≃ₐ[T] L => σ π := fun σ τ e => by
    have := hfix (τ⁻¹ * σ) (by
      simp only at e
      rw [AlgEquiv.mul_apply, e, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply])
    exact (inv_mul_eq_one.1 this).symm
  have hg : (∏ σ : L ≃ₐ[T] L, (X - C (σ π))).Monic := monic_prod_of_monic _ _ fun σ _ => monic_X_sub_C _
  have hdeg : (∏ σ : L ≃ₐ[T] L, (X - C (σ π))).natDegree = Module.finrank T L := by
    rw [natDegree_prod_of_monic _ _ fun σ _ => monic_X_sub_C _]
    simp [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
  have hdvd : (∏ σ : L ≃ₐ[T] L, (X - C (σ π))) ∣ (minpoly T π).map (algebraMap T L) := by
    refine Finset.prod_dvd_of_coprime ((pairwise_coprime_X_sub_C hinj).set_pairwise _) fun σ _ => ?_
    rw [dvd_iff_isRoot, IsRoot, eval_map_algebraMap]
    have := Polynomial.aeval_algHom_apply (σ : L →ₐ[T] L) π (minpoly T π)
    rw [minpoly.aeval, map_zero] at this
    exact this
  refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le hg ((minpoly.monic
    (Algebra.IsIntegral.isIntegral π)).map _) hdvd ?_
  rw [hdeg, natDegree_map]
  exact minpoly.natDegree_le π

theorem deriv_eval {π : L} (hfix : ∀ σ : L ≃ₐ[T] L, σ π = π → σ = 1) :
    aeval π (derivative (minpoly T π)) = ∏ σ ∈ Finset.univ.erase (1 : L ≃ₐ[T] L), (π - σ π) := by
  classical
  rw [aeval_def, eval₂_eq_eval_map, ← derivative_map, map_minpoly hfix, derivative_prod_finset, eval_finsetSum,
    Finset.sum_eq_single (1 : L ≃ₐ[T] L)]
  · simp [eval_prod]
  · intro σ _ hσ
    rw [eval_mul, eval_prod, Finset.prod_eq_zero (i := 1) (Finset.mem_erase.2 ⟨Ne.symm hσ, Finset.mem_univ _⟩)
      (by simp), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

variable (𝔓 : HeightOneSpectrum (𝓞 L)) (𝔮 : HeightOneSpectrum (𝓞 T)) [𝔓.asIdeal.LiesOver 𝔮.asIdeal]

theorem emult_diff (hn : Module.finrank T L ≤ 𝔮.asIdeal.ramificationIdx' 𝔓.asIdeal) (π : 𝓞 L)
    (hπ : 𝔓.valuation L (π : L) = WithZero.exp (-1)) (hfix : ∀ σ : L ≃ₐ[T] L, σ (π : L) = π → σ = 1) :
    emultiplicity 𝔓.asIdeal (differentIdeal (𝓞 T) (𝓞 L)) =
      ∑ σ ∈ Finset.univ.erase (1 : L ≃ₐ[T] L), emultiplicity 𝔓.asIdeal (Ideal.span {σ • π - π}) := by
  classical
  have hx : Algebra.adjoin T {algebraMap (𝓞 L) L π} = ⊤ := adjoin_top hfix
  have hc := conductor_mul_differentIdeal (𝓞 T) T L π hx
  have hP : Prime 𝔓.asIdeal := 𝔓.prime
  have e1 : emultiplicity 𝔓.asIdeal (conductor (𝓞 T) π * differentIdeal (𝓞 T) (𝓞 L)) =
      emultiplicity 𝔓.asIdeal (differentIdeal (𝓞 T) (𝓞 L)) := by
    rw [emultiplicity_mul hP, emultiplicity_eq_zero.2 fun d =>
      MonogenicOrderConductor.conductor_not_le 𝔓 𝔮 hn π hπ hx (Ideal.le_of_dvd d), zero_add]
  have hAx : IsIntegral (𝓞 T) π := IsIntegralClosure.isIntegral (𝓞 T) L π
  have key : aeval π (derivative (minpoly (𝓞 T) π)) = ∏ σ ∈ Finset.univ.erase (1 : L ≃ₐ[T] L), (π - σ • π) := by
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [← aeval_algebraMap_apply, ← aeval_map_algebraMap T, ← derivative_map,
      ← minpoly.isIntegrallyClosed_eq_field_fractions T L hAx, deriv_eval hfix, map_prod]
    refine Finset.prod_congr rfl fun σ _ => ?_
    rw [map_sub, algebraMap.smul']
    rfl
  rw [← e1, hc, key, ← Ideal.prod_span_singleton, Finset.emultiplicity_prod hP]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← neg_sub, Ideal.span_singleton_neg]
end galois

section tower
variable {K T L : Type} [Field K] [Field T] [Field L] [NumberField K] [NumberField T] [NumberField L]
  [Algebra K T] [Algebra T L] [Algebra K L] [IsScalarTower K T L]

theorem emult_tower (𝔓 : HeightOneSpectrum (𝓞 L)) (𝔮 : HeightOneSpectrum (𝓞 T)) [𝔓.asIdeal.LiesOver 𝔮.asIdeal] :
    emultiplicity 𝔓.asIdeal (differentIdeal (𝓞 K) (𝓞 L)) = emultiplicity 𝔓.asIdeal (differentIdeal (𝓞 T) (𝓞 L)) +
      𝔮.asIdeal.ramificationIdx' 𝔓.asIdeal * emultiplicity 𝔮.asIdeal (differentIdeal (𝓞 K) (𝓞 T)) := by
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal (A := 𝓞 K) (B := 𝓞 T) (C := 𝓞 L),
    emultiplicity_mul 𝔓.prime, Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul differentIdeal_ne_bot 𝔮.irreducible
      𝔓.irreducible 𝔓.ne_bot]

theorem emult_tower_int (𝔓 : HeightOneSpectrum (𝓞 L)) (𝔮 : HeightOneSpectrum (𝓞 T)) [𝔓.asIdeal.LiesOver 𝔮.asIdeal] :
    emultiplicity 𝔓.asIdeal (differentIdeal ℤ (𝓞 L)) = emultiplicity 𝔓.asIdeal (differentIdeal (𝓞 T) (𝓞 L)) +
      𝔮.asIdeal.ramificationIdx' 𝔓.asIdeal * emultiplicity 𝔮.asIdeal (differentIdeal ℤ (𝓞 T)) := by
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal (A := ℤ) (B := 𝓞 T) (C := 𝓞 L),
    emultiplicity_mul 𝔓.prime, Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul differentIdeal_ne_bot 𝔮.irreducible
      𝔓.irreducible 𝔓.ne_bot]

theorem emult_unram (𝔮 : HeightOneSpectrum (𝓞 T)) (h : 𝔮.asIdeal.ramificationIdx (𝓞 K) = 1) :
    emultiplicity 𝔮.asIdeal (differentIdeal (𝓞 K) (𝓞 T)) = 0 :=
  emultiplicity_eq_zero.2 (not_dvd_differentIdeal_iff.2 (Ideal.ramificationIdx_eq_one_iff.1 h))

end tower
end TotallyRealModularity.EllipticConductor.ConductorStatementComparison.DifferentExponentTower
end
end
section
open scoped NumberField Classical
open NumberField IsDedekindDomain CharactersWithLocalConditions WeilDeligneTheory
noncomputable section
namespace TotallyRealModularity.EllipticConductor.ConductorStatementComparison.InertiaDifferentExponentSum
open InertiaFieldRamification

theorem emultiplicity_differentIdeal_eq_nPsi₂ (x : Pt) :
    emultiplicity x.v.asIdeal (differentIdeal ℤ (𝓞 x.k)) = ((nPsi x (psi x)).toNat : ℕ∞) := by
  have h0 := CyclicBaseChange.L.TraceIntegralityDifferent.nPsi_psi_nonneg x
  rw [emultiplicity_eq_coe]
  refine ⟨(MonogenicOrderConductor.dvd_iff x _).2 (by omega), fun d => ?_⟩
  have := (MonogenicOrderConductor.dvd_iff x _).1 d
  omega

theorem iOf_one {N : Fld} {P : Ideal Zb} {g : G} (hg : g ∈ Gal N) : iOf N P g = 0 := by
  have : {i : ℕ | InRam N P i g} = Set.univ := Set.eq_univ_of_forall fun i z =>
    ⟨0, zero_mem _, by simp [mem_Gal.1 hg _ (z : N).2]⟩
  rw [iOf, this, Nat.card_univ, Nat.card_eq_zero_of_infinite]

theorem iOf_eq (hR : RamificationGroupProperties) {x : Pt} {N : Fld} [NumberField N] (hN : Lev x N) {π : 𝓞 N} (h1 : π ∈ x.P.under (𝓞 N))
    (h2 : π ∉ (x.P.under (𝓞 N)) ^ 2) {g : G} (hg : g ∈ LocalInertiaGroup x.k x.P) {δ : 𝓞 N}
    (hδ : ((δ : N) : Qb) = g ((π : N) : Qb) - ((π : N) : Qb)) (h0 : δ ≠ 0) (hP : Prime (x.P.under (𝓞 N))) :
    (iOf N x.P g : ℕ∞) = emultiplicity (x.P.under (𝓞 N)) (Ideal.span {δ}) := by
  have key : ∀ i, InRam N x.P i g ↔ δ ∈ (x.P.under (𝓞 N)) ^ (i + 1) := fun i => by
    rw [hR.unif x N i π hN h1 h2 g hg]
    refine ⟨fun ⟨y, hy, e⟩ => ?_, fun h => ⟨δ, h, hδ⟩⟩
    have : y = δ := RingOfIntegers.ext (Subtype.ext (e.trans hδ.symm))
    exact this ▸ hy
  have hsp : Ideal.span {δ} ≠ ⊥ := by simpa using h0
  have hfin := FiniteMultiplicity.of_prime_left hP hsp
  rw [hfin.emultiplicity_eq_multiplicity]
  suffices e : iOf N x.P g = multiplicity (x.P.under (𝓞 N)) (Ideal.span {δ}) by rw [e]
  have hset : {i : ℕ | InRam N x.P i g} = {i | i < multiplicity (x.P.under (𝓞 N)) (Ideal.span {δ})} := by
    ext i
    simp only [Set.mem_ofPred_eq, key]
    rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le, pow_dvd_iff_le_emultiplicity,
      hfin.emultiplicity_eq_multiplicity, Nat.cast_le]
    omega
  rw [iOf, hset]
  exact (Nat.card_congr Fin.equivSubtype.symm).trans (Nat.card_eq_fintype_card.trans (Fintype.card_fin _))


theorem sum_reindex {Q A : Type} [Fintype A] (E : Q ≃ A) (f : Q → ℕ) : (∑ᶠ q, f q) = ∑ a, f (E.symm a) := by
  rw [← finsum_comp_equiv E.symm, finsum_eq_sum_of_fintype]

theorem main (hR : RamificationGroupProperties) (x z : Pt) (hle : x.IsLocalExtension z) (hg : GalOver x.k z.k) :
    nPsi z (psi z) = Nat.card (InertiaQuotientGroup x z.k) * nPsi x (psi x) + dSum x z.k := by
  haveI := x.max
  have hN : Lev x z.k := ⟨z.fd, hg⟩
  have hov : x.P.under (𝓞 z.k) = z.v.asIdeal := by rw [hle.2]; exact z.ov
  letI iKL : Algebra x.k z.k := ClassFieldsTheory.I.alg hg.1
  letI iTL : Algebra (inField x.k z.k x.P) z.k := ClassFieldsTheory.I.alg inField_le
  letI iKT : Algebra x.k (inField x.k z.k x.P) := ClassFieldsTheory.I.alg (le_inField hg.1)
  haveI : IsScalarTower x.k (inField x.k z.k x.P) z.k := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower x.k z.k Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower (inField x.k z.k x.P) z.k Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower x.k (inField x.k z.k x.P) Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨hGal, ρ, rs, rv, rk⟩ := rho_ex (P := x.P) hg
  have qmax : (x.P.under (𝓞 (inField x.k z.k x.P))).IsMaximal := Ideal.IsMaximal.under _ _
  let 𝔮 : HeightOneSpectrum (𝓞 (inField x.k z.k x.P)) := ⟨x.P.under _, qmax.isPrime,
    Ring.ne_bot_of_isMaximal_of_not_isField qmax (RingOfIntegers.not_isField _)⟩
  haveI : z.v.asIdeal.LiesOver 𝔮.asIdeal := ⟨by rw [← hov]; exact (Ideal.under_under _).symm⟩
  haveI : 𝔮.asIdeal.LiesOver x.v.asIdeal := ⟨by rw [← x.ov]; exact (Ideal.under_under _).symm⟩
  haveI : z.v.asIdeal.LiesOver x.v.asIdeal := ⟨by rw [← hov, ← x.ov]; exact (Ideal.under_under _).symm⟩
  obtain ⟨π, hπ⟩ := z.v.intValuation_exists_uniformizer
  have hπv : z.v.valuation z.k (π : z.k) = WithZero.exp (-1) := by
    rw [RingOfIntegers.coe_eq_algebraMap, HeightOneSpectrum.valuation_of_algebraMap, hπ]
  have h1 : π ∈ x.P.under (𝓞 z.k) := by
    rw [hov]
    simpa using (z.v.intValuation_le_pow_iff_mem π 1).1 (by rw [hπ]; simp)
  have h2 : π ∉ (x.P.under (𝓞 z.k)) ^ 2 := by
    rw [hov]
    intro m
    have := (z.v.intValuation_le_pow_iff_mem π 2).2 m
    rw [hπ, WithZero.exp_le_exp] at this
    omega
  have fixI : ∀ g : LocalInertiaGroup x.k x.P, (g : G) ((π : z.k) : Qb) = ((π : z.k) : Qb) → (g : G) ∈ Gal z.k := fun g hgp => by
    obtain ⟨b, hb⟩ := hR.fin x z.k hN
    exact hb g g.2 ((hR.unif x z.k b π hN h1 h2 g g.2).2 ⟨0, zero_mem _, by simp [hgp]⟩)
  have hfix : ∀ σ : z.k ≃ₐ[inField x.k z.k x.P] z.k, σ (π : z.k) = π → σ = 1 := fun σ hσ => by
    obtain ⟨g, rfl⟩ := rs σ
    refine (rk g).2 (fixI g ?_)
    rw [← rv g (π : z.k), hσ]
  have hn : Module.finrank (inField x.k z.k x.P) z.k ≤ 𝔮.asIdeal.ramificationIdx' z.v.asIdeal := by
    rw [finrank_inField hg, Ideal.ramificationIdx'_eq_ramificationIdx _ _ 𝔮.ne_bot, ← hov, (ram_inField hg).1]
  have A1 := DifferentExponentTower.emult_tower_int z.v x.v
  have A2 := DifferentExponentTower.emult_tower (K := x.k) z.v 𝔮
  have A3 := DifferentExponentTower.emult_unram (K := x.k) 𝔮 (ram_inField hg).2
  have A4 := DifferentExponentTower.emult_diff z.v 𝔮 hn π hπv hfix
  have A6 : x.v.asIdeal.ramificationIdx' z.v.asIdeal = Nat.card (InertiaQuotientGroup x z.k) := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ x.v.ne_bot, ← hov, WeilDeligneTheory.ram_eq x.k z.k x.P, galoisFixingSubgroupOfAlgebra_eq_gal, galoisFixingSubgroupOfAlgebra_eq_gal]
    rfl
  have hk : ρ.ker = (Gal z.k).subgroupOf (LocalInertiaGroup x.k x.P) := Subgroup.ext fun g => rk g
  haveI : ((Gal z.k).subgroupOf (LocalInertiaGroup x.k x.P)).Normal := hk ▸ ρ.normal_ker
  let E : InertiaQuotientGroup x z.k ≃* (z.k ≃ₐ[inField x.k z.k x.P] z.k) :=
    (QuotientGroup.quotientMulEquivOfEq hk.symm).trans (QuotientGroup.quotientKerEquivOfSurjective ρ rs)
  have hE : ∀ q, E q = ρ q.out := fun q => by
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  have hP : Prime (x.P.under (𝓞 z.k)) := hov ▸ z.v.prime
  have A5 : (dSum x z.k : ℕ∞) =
      emultiplicity z.v.asIdeal (differentIdeal (𝓞 (inField x.k z.k x.P)) (𝓞 z.k)) := by
    rw [A4, dSum, sum_reindex E.toEquiv (fun q : InertiaQuotientGroup x z.k => iOf z.k x.P q.out), Nat.cast_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ 1)]
    have e1 : iOf z.k x.P (E.toEquiv.symm 1).out = 0 :=
      iOf_one ((rk _).1 (by rw [← hE]; exact E.toEquiv.apply_symm_apply 1))
    rw [e1, Nat.cast_zero, zero_add]
    refine Finset.sum_congr (by congr) fun σ hσ => ?_
    have hgσ : ρ (E.toEquiv.symm σ).out = σ := by rw [← hE]; exact E.toEquiv.apply_symm_apply σ
    have c1 : ((σ • π : 𝓞 z.k) : z.k) = σ (π : z.k) := by
      rw [RingOfIntegers.coe_eq_algebraMap, algebraMap.smul']; rfl
    refine (iOf_eq hR hN h1 h2 (E.toEquiv.symm σ).out.2 (δ := σ • π - π) ?_ ?_ hP).trans (by rw [hov])
    · have : ((σ • π - π : 𝓞 z.k) : z.k) = σ (π : z.k) - (π : z.k) := by
        rw [← c1]; rfl
      have rv' := rv (E.toEquiv.symm σ).out (π : z.k)
      rw [hgσ] at rv'
      rw [this]
      push_cast
      rw [rv']
    · intro h0
      refine (Finset.mem_erase.1 hσ).1 (hfix σ ?_)
      rw [← c1, sub_eq_zero.1 h0]
  have key : ((nPsi z (psi z)).toNat : ℕ∞) = dSum x z.k + Nat.card (InertiaQuotientGroup x z.k) * (nPsi x (psi x)).toNat := by
    rw [← emultiplicity_differentIdeal_eq_nPsi₂ z, A1, A2, A3, mul_zero, add_zero, ← A5, A6, emultiplicity_differentIdeal_eq_nPsi₂ x]
  have key' : (nPsi z (psi z)).toNat = dSum x z.k + Nat.card (InertiaQuotientGroup x z.k) * (nPsi x (psi x)).toNat := by
    exact_mod_cast key
  rw [← Int.toNat_of_nonneg (CyclicBaseChange.L.TraceIntegralityDifferent.nPsi_psi_nonneg x), ← Int.toNat_of_nonneg (CyclicBaseChange.L.TraceIntegralityDifferent.nPsi_psi_nonneg z), key']
  push_cast
  ring

end TotallyRealModularity.EllipticConductor.ConductorStatementComparison.InertiaDifferentExponentSum
end
end
section
namespace TotallyRealModularity.EllipticConductor

theorem hilbOf : HilbOf := fun hR x z hle hg => ConductorStatementComparison.InertiaDifferentExponentSum.main hR x z hle hg

end TotallyRealModularity.EllipticConductor
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
noncomputable section
namespace TotallyRealModularity.EllipticConductor.ConductorInduction₂

lemma sum_conj (I A : Subgroup G) (c : G) (h1 : ∀ g ∈ I, c⁻¹ * g * c ∈ I) (h2 : ∀ g ∈ I, c * g * c⁻¹ ∈ I)
    (h3 : ∀ g ∈ I ⊓ A, c⁻¹ * g * c ∈ A) (h4 : ∀ g ∈ I ⊓ A, c * g * c⁻¹ ∈ A)
    (F : G → ℂ) (hF : ∀ g ∈ I, ∀ h ∈ I ⊓ A, F (g * h) = F g) :
    ∑ᶠ q : I ⧸ A.subgroupOf I, F (c⁻¹ * (q.out : G) * c) = ∑ᶠ q : I ⧸ A.subgroupOf I, F (q.out : G) := by
  let e : I ⧸ A.subgroupOf I → I ⧸ A.subgroupOf I :=
    fun q => QuotientGroup.mk ⟨c⁻¹ * (q.out : G) * c, h1 _ q.out.2⟩
  refine finsum_eq_of_bijective e ⟨?_, ?_⟩ fun q => ?_
  · intro a b hab
    have h5 := QuotientGroup.eq.1 hab
    rw [Subgroup.mem_subgroupOf] at h5
    have h6 : (c⁻¹ * (a.out : G) * c)⁻¹ * (c⁻¹ * (b.out : G) * c) ∈ I :=
      I.mul_mem (I.inv_mem (h1 _ a.out.2)) (h1 _ b.out.2)
    have h7 := h4 _ ⟨h6, by simpa using h5⟩
    have h8 : c * ((c⁻¹ * (a.out : G) * c)⁻¹ * (c⁻¹ * (b.out : G) * c)) * c⁻¹ = (a.out : G)⁻¹ * b.out := by group
    rw [h8] at h7
    rw [← a.out_eq', ← b.out_eq']
    refine QuotientGroup.eq.2 ?_
    rw [Subgroup.mem_subgroupOf]
    simpa using h7
  · intro q
    refine ⟨QuotientGroup.mk ⟨c * (q.out : G) * c⁻¹, h2 _ q.out.2⟩, ?_⟩
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf I) (⟨c * (q.out : G) * c⁻¹, h2 _ q.out.2⟩ : I)
    have hA : ((h : I) : G) ∈ A := Subgroup.mem_subgroupOf.1 h.2
    have hI : ((h : I) : G) ∈ I := (h : I).2
    have h5 := h3 _ ⟨I.inv_mem hI, A.inv_mem hA⟩
    simp only [e]
    rw [hh]
    refine Eq.trans (QuotientGroup.eq.2 ?_) (QuotientGroup.out_eq' q)
    rw [Subgroup.mem_subgroupOf]
    convert h5 using 1
    push_cast
    group
  · obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf I) (⟨c⁻¹ * (q.out : G) * c, h1 _ q.out.2⟩ : I)
    simp only [e]
    rw [hh]
    exact (hF _ (h1 _ q.out.2) _ ⟨(h : I).2, Subgroup.mem_subgroupOf.1 h.2⟩).symm

lemma sum_sub (I J A : Subgroup G) (hJ : J ≤ I) (F : G → ℂ)
    (hF : ∀ g ∈ I, ∀ h ∈ I ⊓ A, F (g * h) = F g) (hz : ∀ g ∈ I, g ∉ J → F g = 0) :
    ∑ᶠ q : I ⧸ A.subgroupOf I, F (q.out : G) = ∑ᶠ q : J ⧸ A.subgroupOf J, F (q.out : G) := by
  let e : J ⧸ A.subgroupOf J → I ⧸ A.subgroupOf I := fun q => QuotientGroup.mk ⟨q.out, hJ q.out.2⟩
  have inj : Function.Injective e := by
    intro a b hab
    have h5 := QuotientGroup.eq.1 hab
    rw [Subgroup.mem_subgroupOf] at h5
    rw [← a.out_eq', ← b.out_eq']
    refine QuotientGroup.eq.2 ?_
    rw [Subgroup.mem_subgroupOf]
    simpa using h5
  have val : ∀ q, F ((e q).out : G) = F (q.out : G) := fun q => by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf I) (⟨q.out, hJ q.out.2⟩ : I)
    simp only [e]
    rw [hh]
    exact hF _ (hJ q.out.2) _ ⟨(h : I).2, Subgroup.mem_subgroupOf.1 h.2⟩
  have h1 := finsum_mem_range (f := fun q : I ⧸ A.subgroupOf I => F (q.out : G)) inj
  simp only [val] at h1
  rw [← h1, ← finsum_mem_univ]
  refine finsum_mem_inter_support_eq _ _ _ ?_
  ext q
  simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Function.mem_support, Set.mem_range]
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  have hq : (q.out : G) ∈ J := by
    by_contra h'
    exact h (hz _ q.out.2 h')
  refine ⟨QuotientGroup.mk ⟨q.out, hq⟩, ?_⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf J) (⟨q.out, hq⟩ : J)
  simp only [e]
  rw [hh]
  refine Eq.trans (QuotientGroup.eq.2 ?_) (QuotientGroup.out_eq' q)
  rw [Subgroup.mem_subgroupOf]
  simpa using A.inv_mem (Subgroup.mem_subgroupOf.1 h.2)

structure InertiaWeilInductionSetup (I J A W V : Subgroup G) (θ : G → ℂ) : Prop where
  SubgroupLeInertia₂ : J ≤ I
  InertiaInfLeSubgroup : I ⊓ A ≤ J
  IW : I ≤ W
  c1 : ∀ c ∈ W, ∀ g ∈ I, c * g * c⁻¹ ∈ I
  c2 : ∀ c ∈ W, ∀ g ∈ I ⊓ A, c * g * c⁻¹ ∈ A
  MemSubgroupOfMemInertia : ∀ g ∈ I, g ∈ V → g ∈ J
  off : ∀ g, g ∉ V → θ g = 0
  fac : ∀ g ∈ J, ∀ h ∈ J ⊓ A, θ (g * h) = θ g

variable {I J A W V : Subgroup G} {θ : G → ℂ}

lemma InertiaWeilInductionSetup.inv (S : InertiaWeilInductionSetup I J A W V θ) (g : G) (hg : g ∈ I) (h : G) (hh : h ∈ I ⊓ A) : θ (g * h) = θ g := by
  have hJ := S.InertiaInfLeSubgroup hh
  by_cases hgJ : g ∈ J
  · exact S.fac g hgJ h ⟨hJ, hh.2⟩
  · have h1 : g ∉ V := fun h' => hgJ (S.MemSubgroupOfMemInertia g hg h')
    have h2 : g * h ∉ V := fun h' => hgJ (by
      have := S.MemSubgroupOfMemInertia _ (I.mul_mem hg hh.1) h'
      simpa using J.mul_mem this (J.inv_mem hJ))
    rw [S.off _ h1, S.off _ h2]

lemma InertiaWeilInductionSetup.c1' (S : InertiaWeilInductionSetup I J A W V θ) {c : G} (hc : c ∈ W) {g : G} (hg : g ∈ I) : c⁻¹ * g * c ∈ I := by
  simpa using S.c1 _ (W.inv_mem hc) g hg

lemma InertiaWeilInductionSetup.c2' (S : InertiaWeilInductionSetup I J A W V θ) {c : G} (hc : c ∈ W) {g : G} (hg : g ∈ I ⊓ A) : c⁻¹ * g * c ∈ A := by
  simpa using S.c2 _ (W.inv_mem hc) g hg

lemma ind_apply (g : G) (hg : g ∈ W) : induceCharacter W V θ g =
    ∑ᶠ x : W ⧸ V.subgroupOf W, θ ((x.out : G)⁻¹ * g * (x.out : G)) := by
  simp [induceCharacter, subgroupExtendByZero₃, hg]

lemma InertiaWeilInductionSetup.facInd (S : InertiaWeilInductionSetup I J A W V θ) (g : G) (hg : g ∈ I) (h : G) (hh : h ∈ I ⊓ A) :
    induceCharacter W V θ (g * h) = induceCharacter W V θ g := by
  rw [ind_apply _ (W.mul_mem (S.IW hg) (S.IW hh.1)), ind_apply _ (S.IW hg)]
  refine finsum_congr fun x => ?_
  have hc := (x.out).2
  have e : ((x.out : G))⁻¹ * (g * h) * (x.out : G) =
      ((x.out : G)⁻¹ * g * (x.out : G)) * ((x.out : G)⁻¹ * h * (x.out : G)) := by group
  rw [e]
  exact S.inv _ (S.c1' hc hg) _ ⟨S.c1' hc hh.1, S.c2' hc hh⟩

lemma InertiaWeilInductionSetup.sumInd (S : InertiaWeilInductionSetup I J A W V θ) [Finite (I ⧸ A.subgroupOf I)] [Finite (W ⧸ V.subgroupOf W)]
    (i : G → ℕ) (i1 : ∀ c ∈ W, ∀ g ∈ I, i (c⁻¹ * g * c) = i g)
    (i2 : ∀ g ∈ I, ∀ h ∈ I ⊓ A, i (g * h) = i g) :
    ∑ᶠ q : I ⧸ A.subgroupOf I, (i (q.out : G) : ℂ) * induceCharacter W V θ (q.out : G) =
      (V.relIndex W : ℂ) * ∑ᶠ q : J ⧸ A.subgroupOf J, (i (q.out : G) : ℂ) * θ (q.out : G) := by
  let _ := Fintype.ofFinite (I ⧸ A.subgroupOf I)
  let _ := Fintype.ofFinite (W ⧸ V.subgroupOf W)
  let F : G → ℂ := fun g => (i g : ℂ) * θ g
  have hF : ∀ g ∈ I, ∀ h ∈ I ⊓ A, F (g * h) = F g := fun g hg h hh => by
    simp only [F]; rw [i2 g hg h hh, S.inv g hg h hh]
  have hz : ∀ g ∈ I, g ∉ J → F g = 0 := fun g hg hJ => by
    simp only [F]; rw [S.off g fun h' => hJ (S.MemSubgroupOfMemInertia g hg h'), mul_zero]
  have h1 : ∀ x : W ⧸ V.subgroupOf W, ∑ᶠ q : I ⧸ A.subgroupOf I, (i (q.out : G) : ℂ) *
      θ ((x.out : G)⁻¹ * (q.out : G) * (x.out : G)) = ∑ᶠ q : J ⧸ A.subgroupOf J, F (q.out : G) := fun x => by
    have hc := (x.out).2
    rw [← sum_sub I J A S.SubgroupLeInertia₂ F hF hz, ← sum_conj I A (x.out : G) (fun g hg => S.c1' hc hg)
      (fun g hg => S.c1 _ hc g hg) (fun g hg => S.c2' hc hg) (fun g hg => S.c2 _ hc g hg) F hF]
    refine finsum_congr fun q => ?_
    simp only [F]
    rw [i1 _ hc _ q.out.2]
  have h2 : ∀ q : I ⧸ A.subgroupOf I, (i (q.out : G) : ℂ) * induceCharacter W V θ (q.out : G) =
      ∑ x : W ⧸ V.subgroupOf W, (i (q.out : G) : ℂ) * θ ((x.out : G)⁻¹ * (q.out : G) * (x.out : G)) := fun q => by
    rw [ind_apply _ (S.IW q.out.2), finsum_eq_sum_of_fintype, Finset.mul_sum]
  simp only [h2]
  rw [finsum_eq_sum_of_fintype, Finset.sum_comm]
  simp only [← finsum_eq_sum_of_fintype, h1]
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  rfl

lemma ind_one [Finite (W ⧸ V.subgroupOf W)] : induceCharacter W V θ 1 = (V.relIndex W : ℂ) * θ 1 := by
  let _ := Fintype.ofFinite (W ⧸ V.subgroupOf W)
  rw [ind_apply _ W.one_mem, finsum_eq_sum_of_fintype]
  simp only [mul_one, inv_mul_cancel, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card]
  rfl

lemma sum_split (I A : Subgroup G) [Finite (I ⧸ A.subgroupOf I)] (i : G → ℕ) (θ : G → ℂ) (t : ℂ) :
    ∑ᶠ q : I ⧸ A.subgroupOf I, (i (q.out : G) : ℂ) * (t - θ (q.out : G)) =
      ((∑ᶠ q : I ⧸ A.subgroupOf I, i (q.out : G) : ℕ) : ℂ) * t -
        ∑ᶠ q : I ⧸ A.subgroupOf I, (i (q.out : G) : ℂ) * θ (q.out : G) := by
  let _ := Fintype.ofFinite (I ⧸ A.subgroupOf I)
  simp only [finsum_eq_sum_of_fintype, mul_sub, Finset.sum_sub_distrib, Nat.cast_sum, Finset.sum_mul]

lemma card_quot (I J A : Subgroup G) (hJ : J ≤ I) (hA : I ⊓ A ≤ J) :
    Nat.card (I ⧸ A.subgroupOf I) = Nat.card (J ⧸ A.subgroupOf J) * J.relIndex I := by
  have h1 : Nat.card (I ⧸ A.subgroupOf I) = A.relIndex I := rfl
  have h2 : Nat.card (J ⧸ A.subgroupOf J) = A.relIndex J := rfl
  have h3 : A ⊓ J = A ⊓ I := le_antisymm (inf_le_inf_left _ hJ) fun g hg => ⟨hg.1, hA ⟨hg.2, hg.1⟩⟩
  rw [h1, h2, ← Subgroup.inf_relIndex_right A I, ← Subgroup.inf_relIndex_right A J, h3,
    ← h3, Subgroup.relIndex_mul_relIndex _ _ _ inf_le_right hJ, h3]

end TotallyRealModularity.EllipticConductor.ConductorInduction₂
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Complex
open WeilDeligneTheory (Pt LocalInertiaGroup IsCh induceCharacter chQ nrm deligneEpsilon psi sd nPsi cond ptV ptP subgroupExtendByZero₃ ch)
noncomputable section
namespace TotallyRealModularity.EllipticConductor
namespace ConductorInduction₂

lemma gal_anti' {a b : Fld} (h : a ≤ b) : Gal b ≤ Gal a := fun _ hg =>
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg z (h hz)

lemma conj_mem_inertia_of_mem_decomposition₅ {P : Ideal Zb} {g y : G} (hg : g ∈ Dec P) (hy : y ∈ Ine P) : g * y * g⁻¹ ∈ Ine P := by
  intro a
  have h1 := hy (g⁻¹ • a)
  have hg' : g • P = P := hg
  have : g • (y • (g⁻¹ • a) - g⁻¹ • a) ∈ g • P := Ideal.smul_mem_pointwise_smul_iff.2 h1
  rw [hg', smul_sub, smul_smul, smul_smul, smul_inv_smul] at this
  simpa [mul_smul] using this

lemma inRam_mul {N : Fld} {P : Ideal Zb} {i : ℕ} {g h : G} (hh : h ∈ Gal N) :
    InRam N P i (g * h) ↔ InRam N P i g := by
  have e : ∀ z : 𝓞 N, (g * h) ((z : N) : Qb) = g ((z : N) : Qb) := fun z => by
    rw [AlgEquiv.mul_apply, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hh _ (z : N).2]
  simp only [InRam, e]

lemma iOf_mul {N : Fld} {P : Ideal Zb} {g h : G} (hh : h ∈ Gal N) : iOf N P (g * h) = iOf N P g := by
  simp only [iOf, inRam_mul hh]

lemma iOf_conj (R : RamificationGroupProperties) {x : Pt} {N : Fld} (hN : Lev x N) {c g : G} (hc : c ∈ x.D) (hg : g ∈ LocalInertiaGroup x.k x.P) :
    iOf N x.P (c⁻¹ * g * c) = iOf N x.P g := by
  have key : ∀ i, InRam N x.P i (c⁻¹ * g * c) ↔ InRam N x.P i g := fun i => by
    obtain ⟨H, h1, -, h3⟩ := R.grp x N i hN
    have hI : c⁻¹ * g * c ∈ LocalInertiaGroup x.k x.P := by
      refine ⟨?_, ?_⟩
      · simpa using conj_mem_inertia_of_mem_decomposition₅ (Subgroup.inv_mem _ hc.1) hg.1
      · exact (Gal x.k).mul_mem ((Gal x.k).mul_mem ((Gal x.k).inv_mem hc.2) hg.2) hc.2
    constructor
    · intro h
      have := h3 c hc _ ((h1 _).2 ⟨hI, h⟩)
      have e : c * (c⁻¹ * g * c) * c⁻¹ = g := by group
      rw [e] at this
      exact ((h1 _).1 this).2
    · intro h
      have := h3 c⁻¹ (x.D.inv_mem hc) _ ((h1 _).2 ⟨hg, h⟩)
      rw [inv_inv] at this
      exact ((h1 _).1 this).2
  simp only [iOf, key]

lemma inertiaWeilInductionSetup_of_fac {x y : Pt} {N : Fld} {n : ℕ} {θ : G → ℂ} (hle : x.IsLocalExtension y) (hy : y.k ≤ N) (hN : Lev x N)
    (hθ : IsCh y.k y.P n θ) (hf : Fac y N θ) :
    InertiaWeilInductionSetup (LocalInertiaGroup x.k x.P) (LocalInertiaGroup y.k y.P) (Gal N) x.W y.W θ where
  SubgroupLeInertia₂ := fun g hg => ⟨by rw [hle.2]; exact hg.1, gal_anti' hle.1 hg.2⟩
  InertiaInfLeSubgroup := fun g hg => ⟨by rw [← hle.2]; exact hg.1.1, gal_anti' hy hg.2⟩
  IW := (WeilDeligneTheory.weil.le x).1
  c1 := fun c hc g hg => by
    have h := (WeilDeligneTheory.weil.le x).2 hc
    exact ⟨conj_mem_inertia_of_mem_decomposition₅ h.1 hg.1, (Gal x.k).mul_mem ((Gal x.k).mul_mem h.2 hg.2) ((Gal x.k).inv_mem h.2)⟩
  c2 := fun c hc g hg => hN.2.2 c ((WeilDeligneTheory.weil.le x).2 hc).2 g hg.2
  MemSubgroupOfMemInertia := fun g hg hV => ⟨by rw [← hle.2]; exact hg.1, ((WeilDeligneTheory.weil.le y).2 hV).2⟩
  off := fun g hg => by
    obtain ⟨ρ, -, rfl⟩ := hθ
    simp [ch, subgroupExtendByZero₃, hg]
  fac := hf

end ConductorInduction₂
open ConductorInduction₂

theorem aIndOf : AIndOf := fun R hb x y N n θ f hle hy hN hq hθ hf => by
  have S := inertiaWeilInductionSetup_of_fac hle hy hN hθ hf
  refine ⟨fun g hg h hh => S.facInd g hg h hh, ?_⟩
  obtain ⟨-, f', hf0, hq', -, hfi, hrel⟩ := WeilDeligneTheory.weil.sub x y hle
  have hff : f' = f := Nat.pow_right_injective (WeilDeligneTheory.weil.phi x).2.2.1 (hq'.symm.trans hq)
  subst hff
  have hfd := hN.1
  have hfi' := WeilDeligneTheory.gal_fi hfd
  have _fx : Finite (InertiaQuotientGroup x N) := Subgroup.finite_quotient_of_finiteIndex
  have _fy : Finite (InertiaQuotientGroup y N) := Subgroup.finite_quotient_of_finiteIndex
  have _fw : Finite (x.W ⧸ y.W.subgroupOf x.W) := Subgroup.finite_quotient_of_finiteIndex
  have hiy : ∀ g, iOf N y.P g = iOf N x.P g := fun g => by rw [hle.2]
  have hT := S.sumInd (iOf N x.P) (fun c hc g hg => iOf_conj R hN ((WeilDeligneTheory.weil.le x).2 hc) hg)
    (fun g _ h hh => iOf_mul hh.2)
  have h1 := ind_one (W := x.W) (V := y.W) (θ := θ)
  have h2 : θ 1 = n := by
    obtain ⟨ρ, -, rfl⟩ := hθ
    have e : ch ρ 1 = (ρ 1).trace := dif_pos y.W.one_mem
    rw [e, map_one, Matrix.trace_one]
    simp
  have hc := card_quot _ _ (Gal N) S.SubgroupLeInertia₂ S.InertiaInfLeSubgroup
  have hx : nPsi (ptP N hfd x.P x.max) (psi (ptP N hfd x.P x.max)) =
      Nat.card (InertiaQuotientGroup x N) * nPsi x (psi x) + dSum x N := hb x _ ⟨hN.2.1, rfl⟩ hN.2
  have hz : nPsi (ptP N hfd x.P x.max) (psi (ptP N hfd x.P x.max)) =
      Nat.card (InertiaQuotientGroup y N) * nPsi y (psi y) + dSum y N :=
    hb y _ ⟨hy, hle.2.symm⟩ ⟨hy, fun g hg h hh => hN.2.2 g (gal_anti' hle.1 hg) h hh⟩
  have ax : artin x N (induceCharacter x.W y.W θ) = ((dSum x N : ℂ) * induceCharacter x.W y.W θ 1 -
      (y.W.relIndex x.W : ℂ) * ∑ᶠ q : InertiaQuotientGroup y N, (iOf N x.P (q.out : G) : ℂ) * θ (q.out : G)) /
        Nat.card (InertiaQuotientGroup x N) := by
    rw [← hT]
    exact congrArg (· / _) (sum_split _ (Gal N) (iOf N x.P) _ _)
  have ay : artin y N θ = ((dSum y N : ℂ) * θ 1 -
      ∑ᶠ q : InertiaQuotientGroup y N, (iOf N x.P (q.out : G) : ℂ) * θ (q.out : G)) / Nat.card (InertiaQuotientGroup y N) := by
    simp only [artin, dSum, hiy]
    exact congrArg (· / _) (sum_split _ (Gal N) (iOf N x.P) _ _)
  have hb0 : (Nat.card (InertiaQuotientGroup y N) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have ha0 : (Nat.card (InertiaQuotientGroup x N) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hcc : (Nat.card (InertiaQuotientGroup x N) : ℂ) = Nat.card (InertiaQuotientGroup y N) * ((LocalInertiaGroup y.k y.P).relIndex (LocalInertiaGroup x.k x.P) : ℂ) := by
    exact_mod_cast hc
  have he0 : ((LocalInertiaGroup y.k y.P).relIndex (LocalInertiaGroup x.k x.P) : ℂ) ≠ 0 := fun h => ha0 (by rw [hcc, h, mul_zero])
  have key : (dSum x N : ℂ) - dSum y N = Nat.card (InertiaQuotientGroup y N) * (nPsi y (psi y) : ℂ) -
      Nat.card (InertiaQuotientGroup y N) * ((LocalInertiaGroup y.k y.P).relIndex (LocalInertiaGroup x.k x.P) : ℂ) * (nPsi x (psi x) : ℂ) := by
    have := hx.symm.trans hz
    have h3 : ((Nat.card (InertiaQuotientGroup x N) * nPsi x (psi x) + dSum x N : ℤ) : ℂ) =
      ((Nat.card (InertiaQuotientGroup y N) * nPsi y (psi y) + dSum y N : ℤ) : ℂ) := congrArg _ this
    push_cast at h3
    rw [hcc] at h3
    linear_combination h3
  have hbb : (Nat.card (InertiaQuotientGroup y N) : ℂ) * (Nat.card (InertiaQuotientGroup y N) : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hb0
  have hee : ((LocalInertiaGroup y.k y.P).relIndex (LocalInertiaGroup x.k x.P) : ℂ) * ((LocalInertiaGroup y.k y.P).relIndex (LocalInertiaGroup x.k x.P) : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ he0
  rw [ax, ay, h1, h2, hcc, hrel]
  push_cast
  generalize (Nat.card (InertiaQuotientGroup y N) : ℂ) = b at *
  generalize ((LocalInertiaGroup y.k y.P).relIndex (LocalInertiaGroup x.k x.P) : ℂ) = e at *
  generalize (∑ᶠ q : InertiaQuotientGroup y N, (iOf N x.P (q.out : G) : ℂ) * θ (q.out : G)) = T at *
  generalize (dSum x N : ℂ) = D at *
  generalize (dSum y N : ℂ) = D' at *
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  linear_combination ((f' : ℂ) * n * b⁻¹) * key +
    ((f' : ℂ) * n * (nPsi y (psi y) : ℂ) - f' * n * e * (nPsi x (psi x) : ℂ)) * hbb +
    ((f' : ℂ) * (D * n - T) * b⁻¹) * hee

end TotallyRealModularity.EllipticConductor
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open WeilDeligneTheory (Pt LocalInertiaGroup ptV)
open WeierstrassCurve
open TotallyRealModularity.EllipticConductor.NumberFieldRamificationGroups.RamificationGroupTransport
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.EllipticConductor.NumberFieldRamificationGroups.SwanConductorComparison

theorem exists_pm_some_eq_some {K K' : Type} [Field K] [Field K'] (φ : K →+* K') {f : K → K'} (hf : ⇑φ = f) {V : WeierstrassCurve K}
    {V' : WeierstrassCurve K'} (hV : V' = V.map φ) {a b : K} (h : V.toAffine.Nonsingular a b) :
    ∃ h', EllipticTateModule.pm V V' f (.some a b h) = .some (f a) (f b) h' := by
  subst hf hV
  have h' := (Affine.map_nonsingular V φ.injective a b).2 h
  exact ⟨h', dif_pos h'⟩

section
variable {F : Type} [Field F] [NumberField F] (x : Pt) (σ : x.k ≃+* F) {L : Type} [Field L] [NumberField L] [Algebra F L]
  [Algebra F Qb] [Algebra L Qb] [IsScalarTower F L Qb] [Normal F L] (W : WeierstrassCurve F) (W' : WeierstrassCurve Qb)

def ptL : EllipticTateModule.Pt (W.baseChange L) → EllipticTateModule.Pt W' := EllipticTateModule.pm _ W' (algebraMap L Qb)

variable {W W'}
theorem base_eq (hW : W' = W.map (algebraMap F Qb)) : W' = (W.baseChange L).map (algebraMap L Qb) := by
  rw [hW, WeierstrassCurve.baseChange, WeierstrassCurve.map_map, ← IsScalarTower.algebraMap_eq]

theorem fix_eq (hF : ∀ a : x.k, algebraMap F Qb (σ a) = (a : Qb)) (hW : W' = W.map (algebraMap F Qb)) (g : Gal x.k) :
    W' = W'.map ((g.1 : Qb ≃ₐ[ℚ] Qb) : Qb →+* Qb) := by
  rw [hW, WeierstrassCurve.map_map]
  congr 1
  ext a
  obtain ⟨b, rfl⟩ := σ.surjective a
  simp only [RingHom.comp_apply, hF]
  exact (g.2 b).symm

theorem act_ptL (hF : ∀ a : x.k, algebraMap F Qb (σ a) = (a : Qb)) (hW : W' = W.map (algebraMap F Qb)) (g : Gal x.k)
    (Q : EllipticTateModule.Pt (W.baseChange L)) : EllipticTateModule.act W' g.1 (ptL W W' Q) =
      ptL W W' (Affine.Point.map (W' := W.toAffine) ((galRestrict₂ σ L hF g : L ≃ₐ[F] L) : L →ₐ[F] L) Q) := by
  rcases Q with _ | ⟨a, b, h⟩
  · rfl
  · obtain ⟨h', e⟩ := exists_pm_some_eq_some (algebraMap L Qb) rfl (base_eq hW) h
    obtain ⟨h'', e'⟩ := exists_pm_some_eq_some (f := ⇑(g.1 : Qb ≃ₐ[ℚ] Qb)) ((g.1 : Qb ≃ₐ[ℚ] Qb) : Qb →+* Qb) rfl (fix_eq x σ hF hW g) h'
    have hm := (Affine.baseChange_nonsingular W.toAffine (f := ((galRestrict₂ σ L hF g : L ≃ₐ[F] L) : L →ₐ[F] L)) (RingHom.injective _) a b).2 h
    obtain ⟨h₃, e₃⟩ := exists_pm_some_eq_some (algebraMap L Qb) rfl (base_eq hW) hm
    refine (congrArg (EllipticTateModule.pm W' W' _) e).trans (e'.trans (Eq.trans ?_ e₃.symm))
    simp only [Affine.Point.some.injEq]
    exact ⟨(algebraMap_galRestrict σ hF g a).symm, (algebraMap_galRestrict σ hF g b).symm⟩

theorem ptL_injective (hPM : EllipticTateModule.T.PointMapAdditive) (hW : W' = W.map (algebraMap F Qb)) : Function.Injective (ptL (L := L) W W') :=
  ((hPM _ _ _).1 (algebraMap L Qb) W' (base_eq hW)).1

def ptA (hPM : EllipticTateModule.T.PointMapAdditive) (hW : W' = W.map (algebraMap F Qb)) : EllipticTateModule.Pt (W.baseChange L) →+ EllipticTateModule.Pt W' :=
  AddMonoidHom.mk' (ptL W W') ((hPM _ _ _).1 (algebraMap L Qb) W' (base_eq hW)).2.1

theorem nsmul_ptL (hPM : EllipticTateModule.T.PointMapAdditive) (hW : W' = W.map (algebraMap F Qb)) (l : ℕ) (Q : EllipticTateModule.Pt (W.baseChange L)) :
    l • ptL W W' Q = ptL W W' (l • Q) := (map_nsmul (ptA hPM hW) l Q).symm

theorem tor_surj (hPM : EllipticTateModule.T.PointMapAdditive) (hN : EllipticTateModule.T.N1) [W.IsElliptic] (hW : W' = W.map (algebraMap F Qb)) {l : ℕ} (hl : l.Prime)
    (hc : Nat.card (torFix W L l ∅) = l ^ 2) (Q : EllipticTateModule.Pt W') (hQ : l • Q = 0) : ∃ Q₀, l • Q₀ = 0 ∧ ptL (L := L) W W' Q₀ = Q := by
  have hΔ : W'.Δ ≠ 0 := by
    rw [hW, WeierstrassCurve.map_Δ]
    exact (algebraMap F Qb).injective.ne_iff' (map_zero _) |>.2 W.isUnit_Δ.ne_zero
  obtain ⟨-, hf, hcard⟩ := hN Qb W' l hΔ hl.ne_zero
  have hcard := hcard (Nat.cast_ne_zero.2 hl.ne_zero)
  let m : torFix W L l ∅ → {R : EllipticTateModule.Pt W' // l • R = 0} := fun R => ⟨ptL W W' R.1, by
    rw [nsmul_ptL hPM hW, R.2.1]; rfl⟩
  have hm : Function.Injective m := fun a b e =>
    Subtype.ext (ptL_injective hPM hW (congrArg Subtype.val e))
  obtain ⟨R, hR⟩ := (hm.bijective_of_nat_card_le (by rw [hc, hcard])).2 ⟨Q, hQ⟩
  exact ⟨R.1, R.2.1, congrArg Subtype.val hR⟩

variable {P : Ideal (𝓞 L)}

theorem card_fix (hPM : EllipticTateModule.T.PointMapAdditive) (hW : W' = W.map (algebraMap F Qb)) (hF : ∀ a : x.k, algebraMap F Qb (σ a) = (a : Qb))
    (hP : ∀ z : 𝓞 L, z ∈ P ↔ RingOfIntegers.mapRingHom (algebraMap L Qb) z ∈ x.P) {l : ℕ}
    (hs : ∀ Q : EllipticTateModule.Pt W', l • Q = 0 → ∃ Q₀, l • Q₀ = 0 ∧ ptL (L := L) W W' Q₀ = Q) (i : ℕ) :
    Nat.card {Q : EllipticTateModule.Pt W' | l • Q = 0 ∧ ∀ g ∈ LocalInertiaGroup x.k x.P, TotallyRealModularity.EllipticConductor.InRam (imageInQbar L) x.P i g → EllipticTateModule.act W' g Q = Q} =
      Nat.card (torFix W L l (ramGrp F L P i)) := by
  have inj := ptL_injective (L := L) hPM hW
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun R => ⟨ptL W W' R.1, ?_⟩) ⟨fun a b e => ?_, fun R => ?_⟩)
  · refine ⟨by rw [nsmul_ptL hPM hW, R.2.1]; rfl, fun g hg hr => ?_⟩
    rw [show EllipticTateModule.act W' g (ptL W W' R.1) = _ from act_ptL x σ hF hW ⟨g, hg.2⟩ R.1]
    rw [R.2.2 _ ((ram_iff x σ hF hP ⟨g, hg.2⟩ i).1 hr)]
  · exact Subtype.ext (inj (congrArg Subtype.val e))
  · obtain ⟨Q₀, h0, e⟩ := hs R.1 R.2.1
    refine ⟨⟨Q₀, h0, fun γ hγ => ?_⟩, Subtype.ext e⟩
    obtain ⟨g, rfl⟩ := exists_inertia_galRestrict_eq x σ hF hP (ram_zero_of i hγ)
    apply inj
    rw [← act_ptL x σ hF hW, e]
    exact R.2.2 g.1 g.2 ((ram_iff x σ hF hP ⟨g.1, g.2.2⟩ i).2 hγ)

theorem torsionField_le (hW : W' = W.map (algebraMap F Qb)) (hF : ∀ a : x.k, algebraMap F Qb (σ a) = (a : Qb)) {l : ℕ}
    (hs : ∀ Q : EllipticTateModule.Pt W', l • Q = 0 → ∃ Q₀, l • Q₀ = 0 ∧ ptL (L := L) W W' Q₀ = Q) : EllipticTateModule.tf x.k W' l ≤ imageInQbar L := by
  refine sup_le (k_le x σ hF) (IntermediateField.adjoin_le_iff.2 ?_)
  rintro z ⟨a, b, h, h0, hz⟩
  obtain ⟨Q₀, -, e⟩ := hs _ h0
  rcases Q₀ with _ | ⟨c, d, h'⟩
  · exact absurd e (by rintro ⟨⟩)
  · obtain ⟨_, e'⟩ := exists_pm_some_eq_some (algebraMap L Qb) rfl (base_eq hW) h'
    have e2 := e'.symm.trans e
    simp only [Affine.Point.some.injEq] at e2
    rcases hz with rfl | rfl
    · exact ⟨c, e2.1⟩
    · exact ⟨d, e2.2⟩

end

theorem torsionField_le_and_torsionSwanConductor_eq (hPM : EllipticTateModule.T.PointMapAdditive) (hN : EllipticTateModule.T.N1) {F : Type} [Field F] [NumberField F] (x : Pt) (σ : x.k ≃+* F) {L : Type} [Field L]
    [NumberField L] [Algebra F L] [Algebra F Qb] [Algebra L Qb] [IsScalarTower F L Qb] [Normal F L] (W : WeierstrassCurve F)
    [W.IsElliptic] (W' : WeierstrassCurve Qb) (hW : W' = W.map (algebraMap F Qb))
    (hF : ∀ a : x.k, algebraMap F Qb (σ a) = (a : Qb)) {P : Ideal (𝓞 L)}
    (hP : ∀ z : 𝓞 L, z ∈ P ↔ RingOfIntegers.mapRingHom (algebraMap L Qb) z ∈ x.P) {l : ℕ} (hl : l.Prime)
    (hc : Nat.card (torFix W L l ∅) = l ^ 2) :
    EllipticTateModule.tf x.k W' l ≤ imageInQbar L ∧ swanConductorOfTorsionPoints W L P l = TotallyRealModularity.EllipticConductor.torsionSwanConductor x (imageInQbar L) W' l := by
  have hs := tor_surj (L := L) hPM hN hW hl hc
  refine ⟨torsionField_le x σ hW hF hs, ?_⟩
  unfold swanConductorOfTorsionPoints TotallyRealModularity.EllipticConductor.torsionSwanConductor
  refine finsum_congr fun i => ?_
  rw [card_i x σ hF hP (i + 1), card_q x σ hF hP, card_fix x σ hPM hW hF hP hs (i + 1)]

theorem swanConductorTransport_of_PM_of_N1 (hPM : EllipticTateModule.T.PointMapAdditive) (hN : EllipticTateModule.T.N1) : TotallyRealModularity.EllipticConductor.SwanConductorTransport := by
  intro F _ _ k _ σ W _ v l L _ _ _ _ P hl hPp hlo hc
  let x : Pt := ptV k (AutomorphicRepresentationsGL.plE σ v)
  let _ : Algebra F Qb := ((algebraMap k Qb).comp (σ.symm : F →+* k)).toAlgebra
  have hF : ∀ a : k, algebraMap F Qb (σ a) = (a : Qb) := fun a => by
    show ((σ.symm (σ a) : k) : Qb) = a
    rw [σ.symm_apply_apply]
  let τ₀ : L →ₐ[F] Qb := IsAlgClosed.lift
  let t₀ : 𝓞 L →+* Zb := RingOfIntegers.mapRingHom (τ₀ : L →+* Qb)
  have : x.P.IsPrime := x.max.isPrime
  have hund : P.under (𝓞 F) = (x.P.comap t₀).under (𝓞 F) := by
    rw [← hlo.over]
    ext a
    let b : 𝓞 k := RingOfIntegers.mapRingEquiv σ.symm a
    have e1 : RingOfIntegers.mapRingHom σ.toRingHom b = a := (RingOfIntegers.mapRingEquiv σ.symm).symm_apply_apply a
    have e2 : t₀ (algebraMap (𝓞 F) (𝓞 L) a) = algebraMap (𝓞 k) Zb b := RingOfIntegers.ext (τ₀.commutes (a : F))
    have h1 : b ∈ (AutomorphicRepresentationsGL.plE σ v).asIdeal ↔ RingOfIntegers.mapRingHom σ.toRingHom b ∈ v.asIdeal := AutomorphicRepresentationsGL.over_placeTransport σ v b
    have h3 : (AutomorphicRepresentationsGL.plE σ v).asIdeal = x.P.under (𝓞 k) := x.ov.symm
    rw [e1, h3] at h1
    rw [← h1]
    show _ ↔ t₀ (algebraMap (𝓞 F) (𝓞 L) a) ∈ x.P
    rw [e2]
    rfl
  have : IsGaloisGroup Gal(L/F) (𝓞 F) (𝓞 L) := IsGaloisGroup.of_isFractionRing _ (𝓞 F) (𝓞 L) F L
  obtain ⟨s, hs⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 F) (𝓞 L) Gal(L/F) P (x.P.comap t₀) hund
  let _ : Algebra L Qb := ((τ₀ : L →+* Qb).comp (s : L →+* L)).toAlgebra
  have : IsScalarTower F L Qb := .of_algebraMap_eq fun a => by
    show _ = τ₀ (s (algebraMap F L a))
    rw [AlgEquiv.commutes, AlgHom.commutes]
  have hP : ∀ z : 𝓞 L, z ∈ P ↔ RingOfIntegers.mapRingHom (algebraMap L Qb) z ∈ x.P := fun z => by
    have e : RingOfIntegers.mapRingHom (algebraMap L Qb) z = t₀ (s • z) := rfl
    rw [e, ← Ideal.mem_comap, hs]
    exact Ideal.smul_mem_pointwise_smul_iff.symm
  have hW : (W.map (σ.symm : F →+* k)).map (algebraMap k Qb) = W.map (algebraMap F Qb) := by
    rw [WeierstrassCurve.map_map]
    rfl
  obtain ⟨h1, h2⟩ := torsionField_le_and_torsionSwanConductor_eq hPM hN x σ W _ hW hF hP hl hc
  exact ⟨imageInQbar L, lev_nn x σ hF, h1, h2⟩

end TotallyRealModularity.EllipticConductor.NumberFieldRamificationGroups.SwanConductorComparison

namespace TotallyRealModularity.EllipticConductor
theorem swanConductorTransport_holds : SwanConductorTransport := NumberFieldRamificationGroups.SwanConductorComparison.swanConductorTransport_of_PM_of_N1 EllipticTateModule.L.pm EllipticTateModule.L.n1
end TotallyRealModularity.EllipticConductor
end
end
section
namespace TotallyRealModularity.EllipticConductor
theorem hilb : Hilb := hilbOf ramF
end TotallyRealModularity.EllipticConductor
end
