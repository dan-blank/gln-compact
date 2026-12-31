import Mathlib
import Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AuxiliaryPrimeChoice
section
noncomputable section
namespace WeightedShifting
namespace PowerResidueAuxPrime

theorem cyc_root {Gp : Type*} [Group Gp] [Finite Gp] [IsCyclic Gp] {d : ℕ} (hd : d ∣ Nat.card Gp) {x : Gp}
    (hx : x ^ (Nat.card Gp / d) = 1) : ∃ y, y ^ d = x := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Gp)
  have ho : orderOf g = Nat.card Gp := orderOf_eq_card_of_forall_mem_zpowers hg
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg x)
  obtain ⟨m, hm⟩ := hd
  have hpos : 0 < Nat.card Gp := Nat.card_pos
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hm; omega)
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm; omega)
  rw [hm, Nat.mul_div_cancel_left _ hd0, ← zpow_natCast, ← zpow_mul] at hx
  have h1 := orderOf_dvd_iff_zpow_eq_one.2 hx
  rw [ho, hm] at h1
  have h2 : (d : ℤ) ∣ k := by
    have : (d : ℤ) * m ∣ k * m := by exact_mod_cast h1
    exact Int.dvd_of_mul_dvd_mul_right (by exact_mod_cast hm0.ne') this
  obtain ⟨j, rfl⟩ := h2
  exact ⟨g ^ j, by rw [← zpow_natCast, ← zpow_mul, mul_comm]⟩

theorem exists_pow_eq_of_pow_card_sub_one_div_eq_one {F : Type*} [Field F] [Finite F] {d : ℕ} (hd : d ∣ Nat.card F - 1) {x : F} (hx0 : x ≠ 0)
    (hx : x ^ ((Nat.card F - 1) / d) = 1) : ∃ y, y ^ d = x := by
  have hc : Nat.card Fˣ = Nat.card F - 1 := Nat.card_units F
  obtain ⟨y, hy⟩ := cyc_root (Gp := Fˣ) (x := Units.mk0 x hx0) (hc ▸ hd)
    (Units.ext (by rw [hc, Units.val_pow_eq_pow_val, Units.val_mk0, hx, Units.val_one]))
  exact ⟨y, by rw [← Units.val_pow_eq_pow_val, hy, Units.val_mk0]⟩

theorem res_root {R : Type*} [CommRing R] (I : Ideal R) [I.IsMaximal] [Finite (R ⧸ I)] {d : ℕ}
    (hd : d ∣ Nat.card (R ⧸ I) - 1) {u : R} (hu : u ∉ I) (h : u ^ ((Nat.card (R ⧸ I) - 1) / d) - 1 ∈ I) :
    ∃ z : R, u - z ^ d ∈ I := by
  let _ := Ideal.Quotient.field I
  have hx0 : Ideal.Quotient.mk I u ≠ 0 := by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  have hx : (Ideal.Quotient.mk I u) ^ ((Nat.card (R ⧸ I) - 1) / d) = 1 := by
    rw [← map_pow, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk I), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact h
  obtain ⟨y, hy⟩ := exists_pow_eq_of_pow_card_sub_one_div_eq_one hd hx0 hx
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨z, by rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, hy, sub_self]⟩

theorem exists_l2 (N₀ l h : ℕ) (hh : 0 < h) : ∃ p, p.Prime ∧ N₀ < p ∧ p ≠ l ∧ ¬ p ∣ h := by
  obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (N₀ + l + h + 1)
  exact ⟨p, hp2, by omega, by omega, fun hd => absurd (Nat.le_of_dvd hh hd) (by omega)⟩

theorem dvd_of_fix {K : Type*} [Field K] {z : K} {d Q : ℕ} (hz : IsPrimitiveRoot z d) (hd : 0 < d)
    (hQ : 0 < Q) (h : z ^ Q = z) : d ∣ Q - 1 := by
  have z0 : z ≠ 0 := hz.ne_zero hd.ne'
  apply hz.dvd_of_pow_eq_one
  have : z ^ (Q - 1) * z = 1 * z := by rw [← pow_succ, Nat.sub_add_cancel hQ, h, one_mul]
  exact mul_right_cancel₀ z0 this

end PowerResidueAuxPrime
end WeightedShifting
end
end
section
noncomputable section
namespace WeightedShifting
namespace UnitRootsFiniteSet
open NumberField CharactersWithLocalConditions
open scoped Classical

def unitRootSet (L : Fld) (S : Finset (𝓞 L)ˣ) (d : ℕ) : Set Qb :=
  {z | z ^ d = 1 ∨ ∃ u ∈ S, z ^ d = (((u : 𝓞 L) : L) : Qb)}

theorem unitRootSet_finite (L : Fld) (S : Finset (𝓞 L)ˣ) {d : ℕ} (hd : 0 < d) : (unitRootSet L S d).Finite := by
  refine ((Polynomial.nthRoots d (1 : Qb)).toFinset.finite_toSet.union
    (S.biUnion fun u => (Polynomial.nthRoots d (((u : 𝓞 L) : L) : Qb)).toFinset).finite_toSet).subset ?_
  rintro z (hz | ⟨u, hu, hz⟩)
  · exact Or.inl (by simpa [Polynomial.mem_nthRoots hd] using hz)
  · exact Or.inr (by simp only [Finset.coe_biUnion, Set.mem_iUnion]; exact ⟨u, hu, by simpa [Polynomial.mem_nthRoots hd] using hz⟩)

def unitRootKummerField (L : Fld) (S : Finset (𝓞 L)ˣ) (d : ℕ) : Fld := IntermediateField.adjoin ℚ (unitRootSet L S d)

theorem finiteDimensional_kum (L : Fld) (S : Finset (𝓞 L)ˣ) {d : ℕ} (hd : 0 < d) : FiniteDimensional ℚ (unitRootKummerField L S d) := by
  have := (unitRootSet_finite L S hd).to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

theorem mem_kum_of_mem_unitRootSet (L : Fld) (S : Finset (𝓞 L)ˣ) (d : ℕ) {z : Qb} (hz : z ∈ unitRootSet L S d) : z ∈ unitRootKummerField L S d :=
  IntermediateField.subset_adjoin ℚ _ hz

theorem all_units (L : Fld) (I : Ideal (𝓞 L)) (d : ℕ) (S : Finset (𝓞 L)ˣ)
    (hS : Submonoid.closure (S : Set (𝓞 L)ˣ) = ⊤) (h : ∀ u ∈ S, ∃ z : 𝓞 L, (u : 𝓞 L) - z ^ d ∈ I) :
    ∀ u : (𝓞 L)ˣ, ∃ z : 𝓞 L, (u : 𝓞 L) - z ^ d ∈ I := by
  let Mo : Submonoid (𝓞 L)ˣ :=
    { carrier := {u | ∃ z : 𝓞 L, (u : 𝓞 L) - z ^ d ∈ I}
      one_mem' := ⟨1, by simp⟩
      mul_mem' := by
        rintro u v ⟨a, ha⟩ ⟨b, hb⟩
        refine ⟨a * b, ?_⟩
        have : ((u * v : (𝓞 L)ˣ) : 𝓞 L) - (a * b) ^ d = (u : 𝓞 L) * ((v : 𝓞 L) - b ^ d) + b ^ d * ((u : 𝓞 L) - a ^ d) := by
          push_cast; ring
        rw [this]
        exact I.add_mem (I.mul_mem_left _ hb) (I.mul_mem_left _ ha) }
  have hle : Submonoid.closure (S : Set (𝓞 L)ˣ) ≤ Mo := Submonoid.closure_le.2 fun u hu => h u hu
  intro u
  exact hle (hS ▸ Submonoid.mem_top u)

theorem prime_factor_mem {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime] :
    ∀ n : ℕ, n ≠ 0 → (n : R) ∈ P → ∃ p ∈ n.primeFactors, (p : R) ∈ P := by
  intro n
  induction n using Nat.recOnMul with
  | zero => intro h; exact absurd rfl h
  | one => intro _ h; exact absurd ((Ideal.eq_top_iff_one P).2 (by simpa using h)) (Ideal.IsPrime.ne_top inferInstance)
  | prime p hp => intro _ h; exact ⟨p, by simp [hp], h⟩
  | mul a b ha hb =>
    intro h0 h
    have a0 : a ≠ 0 := left_ne_zero_of_mul h0
    have b0 : b ≠ 0 := right_ne_zero_of_mul h0
    rw [Nat.cast_mul] at h
    rcases (inferInstance : P.IsPrime).mem_or_mem h with h | h
    · obtain ⟨p, hp, hpP⟩ := ha a0 h
      exact ⟨p, Nat.primeFactors_mul a0 b0 ▸ Finset.mem_union_left _ hp, hpP⟩
    · obtain ⟨p, hp, hpP⟩ := hb b0 h
      exact ⟨p, Nat.primeFactors_mul a0 b0 ▸ Finset.mem_union_right _ hp, hpP⟩

end UnitRootsFiniteSet
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace LatticeSmallNormDivisibility

variable {p : ℕ} [Fact p.Prime]

theorem lat {V : Type} [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] (L : AddSubgroup V)
    (hL : ∀ (a : ℤ_[p]), ∀ u ∈ L, (a : ℚ_[p]) • u ∈ L)
    (hfd : FiniteDimensional ℚ_[p] (Submodule.span ℚ_[p] (L : Set V))) (K : ℕ) :
    ∃ N : ℕ, ∀ u ∈ L, ‖u‖ ≤ ‖(p : ℚ_[p])‖ ^ N → ∃ u' ∈ L, u = ((p : ℚ_[p]) ^ K) • u' := by
  obtain ⟨b, hbL, hspan, hli⟩ := exists_linearIndependent ℚ_[p] (L : Set V)
  set W := Submodule.span ℚ_[p] (L : Set V)
  let e : b → W := fun x => ⟨x, Submodule.subset_span (hbL x.2)⟩
  have hle : LinearIndependent ℚ_[p] e := LinearIndependent.of_comp W.subtype hli
  have : Finite b := hle.finite_of_isNoetherian
  have : Fintype b := Fintype.ofFinite b
  let T : (b → ℚ_[p]) →ₗ[ℚ_[p]] V := Fintype.linearCombination ℚ_[p] ((↑) : b → V)
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    exact funext (Fintype.linearIndependent_iff.1 hli c hc)
  have hrange : ∀ u ∈ W, u ∈ LinearMap.range T := by
    intro u hu
    rwa [Fintype.range_linearCombination, Subtype.range_coe, hspan]
  let e' := LinearEquiv.ofInjective T hinj
  have : FiniteDimensional ℚ_[p] (LinearMap.range T) := LinearEquiv.finiteDimensional e'
  let S := LinearMap.toContinuousLinearMap (e'.symm : LinearMap.range T →ₗ[ℚ_[p]] (b → ℚ_[p]))
  have hp1 : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  have hp0 : 0 < ‖(p : ℚ_[p])‖ := by
    rw [norm_pos_iff]; exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (‖S‖ + 1) by positivity) hp1
  refine ⟨K + n, fun u hu hsm => ?_⟩
  have hpK : ((p : ℚ_[p]) ^ K) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  set u' := ((p : ℚ_[p]) ^ K)⁻¹ • u
  have hu'W : u' ∈ W := W.smul_mem _ (Submodule.subset_span hu)
  have hu'n : ‖u'‖ ≤ ‖(p : ℚ_[p])‖ ^ n := by
    rw [norm_smul, norm_inv, norm_pow]
    rw [pow_add] at hsm
    calc (‖(p : ℚ_[p])‖ ^ K)⁻¹ * ‖u‖ ≤ (‖(p : ℚ_[p])‖ ^ K)⁻¹ * (‖(p : ℚ_[p])‖ ^ K * ‖(p : ℚ_[p])‖ ^ n) :=
          mul_le_mul_of_nonneg_left hsm (by positivity)
      _ = _ := by field_simp
  let w : LinearMap.range T := ⟨u', hrange u' hu'W⟩
  set c := e'.symm w
  have hTc : T c = u' := by
    rw [← LinearEquiv.ofInjective_apply T (h := hinj) c]
    exact congrArg Subtype.val (e'.apply_symm_apply w)
  have hc : ‖c‖ ≤ 1 := by
    have h1 : ‖c‖ ≤ ‖S‖ * ‖w‖ := S.le_opNorm w
    have h2 : ‖w‖ = ‖u'‖ := rfl
    have h3 : ‖S‖ * ‖(p : ℚ_[p])‖ ^ n ≤ 1 := by
      have := hn.le
      rw [le_div_iff₀ (by positivity)] at this
      nlinarith [norm_nonneg S, pow_nonneg (norm_nonneg (p : ℚ_[p])) n]
    calc ‖c‖ ≤ ‖S‖ * ‖u'‖ := h2 ▸ h1
      _ ≤ ‖S‖ * ‖(p : ℚ_[p])‖ ^ n := mul_le_mul_of_nonneg_left hu'n (norm_nonneg S)
      _ ≤ 1 := h3
  refine ⟨u', ?_, ?_⟩
  · rw [← hTc]
    simp only [T, Fintype.linearCombination_apply]
    refine AddSubgroup.sum_mem _ fun i _ => ?_
    have hci : ‖c i‖ ≤ 1 := (norm_le_pi_norm c i).trans hc
    exact hL ⟨c i, hci⟩ _ (hbL i.2)
  · simp only [u', smul_smul, mul_inv_cancel₀ hpK, one_smul]

end LatticeSmallNormDivisibility
end WeightedShifting
end
end
section
open Polynomial
noncomputable section
namespace WeightedShifting
namespace MonicFactorCharpoly
variable {T : Type} [CommRing T]
theorem monic_mul_eq_C {Pm H : T[X]} (hP : Pm.Monic) {n : ℕ} (hn : Pm.natDegree = n) {F : T[X]}
    (hF : F.natDegree ≤ n) (h : F = Pm * H) : H = C (H.coeff 0) := by
  by_cases h0 : H = 0
  · simp [h0]
  have hd : (Pm * H).natDegree = n + H.natDegree := by
    rw [hP.natDegree_mul' (by simpa using h0), hn]
  have : H.natDegree = 0 := by have := h ▸ hF; omega
  exact eq_C_of_natDegree_eq_zero this
theorem cp_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) T) (Pm c₂ Q A B : T[X]) (Ξ : T) (hP : Pm.Monic)
    (hn : Pm.natDegree = n) (hdiv : C Ξ * (M.charpoly * c₂) = Q * Pm) (hb : A * Pm + B * c₂ = 1) :
    C Ξ * M.charpoly = C Ξ * Pm := by
  have e : C Ξ * M.charpoly = Pm * (A * (C Ξ * M.charpoly) + B * Q) := by
    calc C Ξ * M.charpoly = C Ξ * M.charpoly * (A * Pm + B * c₂) := by rw [hb, mul_one]
      _ = Pm * (A * (C Ξ * M.charpoly)) + B * (C Ξ * (M.charpoly * c₂)) := by ring
      _ = _ := by rw [hdiv]; ring
  rcases subsingleton_or_nontrivial T with hT | hT
  · exact Subsingleton.elim _ _
  have hF : (C Ξ * M.charpoly).natDegree ≤ n :=
    (natDegree_C_mul_le _ _).trans (by rw [Matrix.charpoly_natDegree_eq_dim]; simp)
  have hH := monic_mul_eq_C hP hn hF e
  have key : C Ξ * M.charpoly = Pm * C ((A * (C Ξ * M.charpoly) + B * Q).coeff 0) := e.trans (congrArg _ hH)
  have hc : (C Ξ * M.charpoly).coeff n = Ξ := by
    rw [coeff_C_mul]
    have h1 := (Matrix.charpoly_monic M).coeff_natDegree
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h1
    rw [h1, mul_one]
  have hc' := congrArg (fun f => f.coeff n) key
  simp only [coeff_mul_C, hc] at hc'
  have hPn : Pm.coeff n = 1 := hn ▸ hP.coeff_natDegree
  rw [hPn, one_mul] at hc'
  rw [key, ← hc', mul_comm]
end MonicFactorCharpoly
end WeightedShifting
end
end
section
open Polynomial
noncomputable section
namespace WeightedShifting
namespace ScaleRootsBezout
variable {R : Type*} [CommRing R]

theorem sr_comp (p : R[X]) (s : Rˣ) :
    p.scaleRoots (s : R) = C ((s : R) ^ p.natDegree) * p.comp (C ((s⁻¹ : Rˣ) : R) * X) := by
  ext i
  rw [coeff_scaleRoots, coeff_C_mul, comp_C_mul_X_coeff]
  by_cases hi : i ≤ p.natDegree
  · have e : (s : R) ^ p.natDegree = (s : R) ^ (p.natDegree - i) * (s : R) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi]
    have u : (s : R) ^ i * ((s⁻¹ : Rˣ) : R) ^ i = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    rw [e]
    calc p.coeff i * (s : R) ^ (p.natDegree - i)
        = p.coeff i * (s : R) ^ (p.natDegree - i) * ((s : R) ^ i * ((s⁻¹ : Rˣ) : R) ^ i) := by rw [u, mul_one]
      _ = _ := by ring
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

theorem comp_sr (p : R[X]) (s : Rˣ) :
    p.comp (C ((s⁻¹ : Rˣ) : R) * X) = C (((s⁻¹ : Rˣ) : R) ^ p.natDegree) * p.scaleRoots (s : R) := by
  rw [sr_comp, ← mul_assoc, ← C_mul, ← mul_pow, Units.inv_mul, one_pow, C_1, one_mul]

theorem charpoly_units_smul_eq_scaleRoots {n : Type*} [Fintype n] [DecidableEq n] [Nontrivial R] (M : Matrix n n R) (s : Rˣ) :
    ((s : R) • M).charpoly = M.charpoly.scaleRoots (s : R) := by
  rw [sr_comp, Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly, Matrix.charpoly]
  have h := (compRingHom (C ((s⁻¹ : Rˣ) : R) * X)).map_det M.charmatrix
  rw [coe_compRingHom_apply] at h
  rw [h, map_pow, ← Matrix.det_smul]
  congr 1
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp only [Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply_eq,
      coe_compRingHom_apply, sub_comp, X_comp, C_comp, smul_eq_mul]
    rw [mul_sub, ← mul_assoc, ← C_mul, Units.mul_inv, C_1, one_mul, ← C_mul]
  · simp only [Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply_ne _ _ _ hij,
      coe_compRingHom_apply, neg_comp, C_comp, smul_eq_mul]
    rw [mul_neg, ← C_mul]

theorem bezout_scaleRoots {m : ℕ} {P Q A B : R[X]} (v d : Rˣ) {a : R} (hP : P.natDegree = m) (hQ : Q.natDegree = m)
    (h : A * P.scaleRoots (v : R) + B * Q = C a) :
    ∃ A' B' : R[X], A' * P.scaleRoots ((v * d : Rˣ) : R) + B' * Q.scaleRoots (d : R) = C a := by
  have h2 := congrArg (fun f => f.comp (C ((d⁻¹ : Rˣ) : R) * X)) h
  simp only [add_comp, mul_comp, C_comp] at h2
  have hq : (C ((v⁻¹ : Rˣ) : R) * X).comp (C ((d⁻¹ : Rˣ) : R) * X) = C (((v * d)⁻¹ : Rˣ) : R) * X := by
    rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul]
    congr 2
    rw [mul_inv_rev, Units.val_mul, mul_comm]
  have k1 : (P.scaleRoots (v : R)).comp (C ((d⁻¹ : Rˣ) : R) * X) =
      C ((v : R) ^ m * (((v * d)⁻¹ : Rˣ) : R) ^ m) * P.scaleRoots ((v * d : Rˣ) : R) := by
    rw [sr_comp P v, mul_comp, C_comp, comp_assoc, hq, comp_sr, hP, C_mul, mul_assoc]
  rw [k1, comp_sr Q d, hQ] at h2
  exact ⟨A.comp (C ((d⁻¹ : Rˣ) : R) * X) * C ((v : R) ^ m * (((v * d)⁻¹ : Rˣ) : R) ^ m),
    B.comp (C ((d⁻¹ : Rˣ) : R) * X) * C (((d⁻¹ : Rˣ) : R) ^ m), by rw [← h2]; ring⟩

theorem res_comp {m : ℕ} {P Q : R[X]} (v : Rˣ) (hP : P.natDegree = m) (hQ : Q.natDegree = m) :
    resultant P (Q.comp (C (v : R) * X)) m m = resultant (P.scaleRoots (v : R)) Q m m := by
  have e1 := comp_sr Q v⁻¹
  rw [inv_inv, hQ] at e1
  rw [e1, resultant_C_mul_right]
  have e2 : Q = (Q.scaleRoots ((v⁻¹ : Rˣ) : R)).scaleRoots (v : R) := by
    rw [← scaleRoots_mul, Units.inv_mul, scaleRoots_one]
  have h3 := resultant_scaleRoots P (Q.scaleRoots ((v⁻¹ : Rˣ) : R)) (v : R)
  simp only [natDegree_scaleRoots, hP, hQ] at h3
  rw [← e2] at h3
  rw [h3, ← pow_mul]

end ScaleRootsBezout
end WeightedShifting
end
end
