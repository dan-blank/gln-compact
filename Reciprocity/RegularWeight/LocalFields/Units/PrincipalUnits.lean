import Mathlib
import ForMathlib.Compatibility.ShortNames
import Reciprocity.RegularWeight.Families.Classicality.Statements
import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
section

namespace FramedDeformation.PrincipalUnitNorm
variable {l : ℕ} [Fact l.Prime]

theorem norm_one_of_near {x : PadicAlgCl l} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have e : x = 1 + (x - 1) := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact (ne_of_gt h))]
  rw [norm_one]; exact max_eq_left h.le

theorem near_mul {x y : PadicAlgCl l} (hx : ‖x - 1‖ < 1) (hy : ‖y - 1‖ < 1) : ‖x * y - 1‖ < 1 := by
  have e : x * y - 1 = x * (y - 1) + (x - 1) := by ring
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ hx)
  rw [norm_mul, norm_one_of_near hx, one_mul]; exact hy

theorem near_inv {x : PadicAlgCl l} (hx : ‖x - 1‖ < 1) : ‖x⁻¹ - 1‖ < 1 := by
  have h1 := norm_one_of_near hx
  have hx0 : x ≠ 0 := by intro h; rw [h, norm_zero] at h1; exact zero_ne_one h1
  have e : x⁻¹ - 1 = x⁻¹ * (1 - x) := by field_simp
  rw [e, norm_mul, norm_inv, h1, inv_one, one_mul, norm_sub_rev]; exact hx

theorem near_pow {x : PadicAlgCl l} (hx : ‖x - 1‖ < 1) (n : ℕ) : ‖x ^ n - 1‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact near_mul ih hx

theorem near_zpow {x : PadicAlgCl l} (hx : ‖x - 1‖ < 1) (k : ℤ) : ‖x ^ k - 1‖ < 1 := by
  cases k with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact near_pow hx n
  | negSucc n => rw [zpow_negSucc]; exact near_inv (near_pow hx _)

theorem near_sum (f : ℕ → PadicAlgCl l) (hf : ∀ i, ‖f i‖ < 1) (n : ℕ) :
    ‖∑ i ∈ Finset.range n, f i‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ih (hf n))

theorem norm_prime_cast {p : ℕ} (hp : p.Prime) (hpl : p ≠ l) : ¬ ‖(p : PadicAlgCl l)‖ < 1 := by
  intro h
  have e : ((p : ℚ_[l]) : PadicAlgCl l) = (p : PadicAlgCl l) := map_natCast _ p
  rw [← e, PadicAlgCl.norm_extends, Padic.norm_natCast_lt_one_iff] at h
  exact hpl ((Nat.prime_dvd_prime_iff_eq (Fact.out : l.Prime) hp).1 h).symm

theorem root_far {p : ℕ} (hp : p.Prime) (hpl : p ≠ l) {z : PadicAlgCl l} (hz : z ^ p = 1) (hz1 : z ≠ 1) :
    ¬ ‖z - 1‖ < 1 := by
  intro h
  have hs : ∑ i ∈ Finset.range p, z ^ i = 0 := by
    have e := geom_sum_mul z p
    rw [hz, sub_self] at e
    exact (mul_eq_zero.1 e).resolve_right (sub_ne_zero.2 hz1)
  have e2 : ∑ i ∈ Finset.range p, (z ^ i - 1) = - (p : PadicAlgCl l) := by
    rw [Finset.sum_sub_distrib, hs]; simp
  have := near_sum (fun i => z ^ i - 1) (fun i => near_pow h i) p
  rw [e2, norm_neg] at this
  exact norm_prime_cast hp hpl this

end FramedDeformation.PrincipalUnitNorm
end
section

namespace FramedDeformation.RootOfUnityCongruence
open FramedDeformation.PrincipalUnitNorm
variable {l : ℕ} [Fact l.Prime]

theorem cross_core (l₂ N₀ : ℕ) (z a b u : PadicAlgCl l) (k : ℤ) (h2 : l₂.Prime) (h2l : l₂ ≠ l)
    (hco : N₀.Coprime l₂) (hz : z ^ l₂ = 1) (hz1 : z ≠ 1) (ha : ‖a ^ N₀ - 1‖ < 1)
    (hb : ‖b ^ N₀ - 1‖ < 1) (hu : ‖u ^ N₀ - 1‖ < 1) (hu0 : u ≠ 0) : z * a * b ≠ u ^ k := by
  intro he
  have ha0 : a ^ N₀ ≠ 0 := by
    intro h; have := norm_one_of_near ha; rw [h, norm_zero] at this; exact zero_ne_one this
  have hb0 : b ^ N₀ ≠ 0 := by
    intro h; have := norm_one_of_near hb; rw [h, norm_zero] at this; exact zero_ne_one this
  have hp : (z * a * b) ^ N₀ = (u ^ N₀) ^ k := by
    rw [he, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  rw [mul_pow, mul_pow] at hp
  have key : z ^ N₀ = (u ^ N₀) ^ k * (a ^ N₀ * b ^ N₀)⁻¹ := by
    rw [← hp]; field_simp
  have hn : ‖z ^ N₀ - 1‖ < 1 := by
    rw [key]; exact near_mul (near_zpow hu k) (near_inv (near_mul ha hb))
  have hne : z ^ N₀ ≠ 1 := by
    intro h
    have := pow_gcd_eq_one.2 ⟨h, hz⟩
    rw [Nat.Coprime.gcd_eq_one hco, pow_one] at this
    exact hz1 this
  have hr : (z ^ N₀) ^ l₂ = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]
  exact root_far h2 h2l hr hne hn

end FramedDeformation.RootOfUnityCongruence
end
section

namespace FramedDeformation.UnitBallResidue
open Polynomial
variable {l : ℕ} [Fact l.Prime]

noncomputable def ClosedUnitBallSubring₁₂ (l : ℕ) [Fact l.Prime] : ValuationSubring (PadicAlgCl l) :=
  (Valued.v : Valuation (PadicAlgCl l) NNReal).valuationSubring

theorem mem_closedUnitBallSubring (x : PadicAlgCl l) : x ∈ ClosedUnitBallSubring₁₂ l ↔ ‖x‖ ≤ 1 := by
  unfold ClosedUnitBallSubring₁₂
  rw [Valuation.mem_valuationSubring_iff]
  show ‖x‖₊ ≤ 1 ↔ ‖x‖ ≤ 1
  rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]

theorem unit_iff (r : ClosedUnitBallSubring₁₂ l) : IsUnit r ↔ ‖(r : PadicAlgCl l)‖ = 1 := by
  have hr := (mem_closedUnitBallSubring _).1 r.2
  constructor
  · rintro ⟨u, rfl⟩
    have h1 := congrArg (fun x : ClosedUnitBallSubring₁₂ l => (x : PadicAlgCl l)) u.mul_inv
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at h1
    have hs := (mem_closedUnitBallSubring _).1 ((u⁻¹ : (ClosedUnitBallSubring₁₂ l)ˣ) : ClosedUnitBallSubring₁₂ l).2
    have h2 := congrArg norm h1
    rw [norm_mul, norm_one] at h2
    have := norm_nonneg ((u : ClosedUnitBallSubring₁₂ l) : PadicAlgCl l)
    have := norm_nonneg (((u⁻¹ : (ClosedUnitBallSubring₁₂ l)ˣ) : ClosedUnitBallSubring₁₂ l) : PadicAlgCl l)
    nlinarith
  · intro h
    have h0 : (r : PadicAlgCl l) ≠ 0 := by intro e; rw [e, norm_zero] at h; exact zero_ne_one h
    have hi : (r : PadicAlgCl l)⁻¹ ∈ ClosedUnitBallSubring₁₂ l := by rw [mem_closedUnitBallSubring, norm_inv, h, inv_one]
    refine IsUnit.of_mul_eq_one (a := r) ⟨_, hi⟩ ?_
    apply Subtype.ext
    show (r : PadicAlgCl l) * (r : PadicAlgCl l)⁻¹ = 1
    exact mul_inv_cancel₀ h0

theorem res_zero (r : ClosedUnitBallSubring₁₂ l) : IsLocalRing.residue (ClosedUnitBallSubring₁₂ l) r = 0 ↔ ‖(r : PadicAlgCl l)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, unit_iff]
  have hr := (mem_closedUnitBallSubring _).1 r.2
  exact ⟨fun h => lt_of_le_of_ne hr h, fun h => h.ne⟩

end FramedDeformation.UnitBallResidue
end
section

namespace FramedDeformation.IntegralRootCloseness
open Polynomial FramedDeformation.UnitBallResidue
variable {l : ℕ} [Fact l.Prime]

theorem root_int (p : Polynomial (ClosedUnitBallSubring₁₂ l)) (hp : p.Monic) (a : PadicAlgCl l)
    (ha : (p.map (algebraMap (ClosedUnitBallSubring₁₂ l) (PadicAlgCl l))).eval a = 0) : ‖a‖ ≤ 1 := by
  have hi : IsIntegral (ClosedUnitBallSubring₁₂ l) a := ⟨p, hp, by rw [← eval_map]; exact ha⟩
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ClosedUnitBallSubring₁₂ l) (K := PadicAlgCl l)).1 hi
  rw [← hy]
  exact (mem_closedUnitBallSubring _).1 y.2

theorem exists_close (a : PadicAlgCl l) (s : Multiset (PadicAlgCl l))
    (h : ‖(s.map fun b => a - b).prod‖ < 1) : ∃ b ∈ s, ‖a - b‖ < 1 := by
  induction s using Multiset.induction_on with
  | empty => simp at h
  | cons b t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul] at h
    by_cases hb : ‖a - b‖ < 1
    · exact ⟨b, Multiset.mem_cons_self _ _, hb⟩
    · have h1 : 1 ≤ ‖a - b‖ := le_of_not_gt hb
      have h2 : ‖(t.map fun b => a - b).prod‖ < 1 := by
        have := norm_nonneg (t.map fun b => a - b).prod
        nlinarith
      obtain ⟨c, hc, hc'⟩ := ih h2
      exact ⟨c, Multiset.mem_cons_of_mem hc, hc'⟩

end FramedDeformation.IntegralRootCloseness
end
section

namespace FramedDeformation.PolynomialEvalCloseness
open Polynomial FramedDeformation.UnitBallResidue FramedDeformation.IntegralRootCloseness
variable {l : ℕ} [Fact l.Prime]

theorem norm_le_of_close {x y : PadicAlgCl l} (hx : ‖x‖ ≤ 1) (h : ‖x - y‖ < 1) : ‖y‖ ≤ 1 := by
  have e : y = x + -(x - y) := by ring
  rw [e]
  refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le hx ?_)
  rw [norm_neg]; exact h.le

theorem eval_close (m : ℕ) (A B : Matrix (Fin m) (Fin m) (PadicAlgCl l)) (hA : ∀ i j, ‖A i j‖ ≤ 1)
    (hAB : ∀ i j, ‖A i j - B i j‖ < 1) (a : PadicAlgCl l) (ha : a ∈ A.charpoly.roots) :
    ‖a‖ ≤ 1 ∧ ‖B.charpoly.eval a‖ < 1 := by
  have hB : ∀ i j, ‖B i j‖ ≤ 1 := fun i j => norm_le_of_close (hA i j) (hAB i j)
  let A' : Matrix (Fin m) (Fin m) (ClosedUnitBallSubring₁₂ l) := fun i j => ⟨A i j, (mem_closedUnitBallSubring _).2 (hA i j)⟩
  let B' : Matrix (Fin m) (Fin m) (ClosedUnitBallSubring₁₂ l) := fun i j => ⟨B i j, (mem_closedUnitBallSubring _).2 (hB i j)⟩
  have eA : A'.map (algebraMap (ClosedUnitBallSubring₁₂ l) (PadicAlgCl l)) = A := by ext i j; rfl
  have eB : B'.map (algebraMap (ClosedUnitBallSubring₁₂ l) (PadicAlgCl l)) = B := by ext i j; rfl
  have cA : A.charpoly = A'.charpoly.map (algebraMap (ClosedUnitBallSubring₁₂ l) (PadicAlgCl l)) := by
    rw [← eA, Matrix.charpoly_map]
  have cB : B.charpoly = B'.charpoly.map (algebraMap (ClosedUnitBallSubring₁₂ l) (PadicAlgCl l)) := by
    rw [← eB, Matrix.charpoly_map]
  have hroot : A.charpoly.eval a = 0 :=
    (mem_roots (Matrix.charpoly_monic A).ne_zero).1 ha
  have ha1 : ‖a‖ ≤ 1 := root_int A'.charpoly (Matrix.charpoly_monic A') a (cA ▸ hroot)
  refine ⟨ha1, ?_⟩
  let a' : ClosedUnitBallSubring₁₂ l := ⟨a, (mem_closedUnitBallSubring _).2 ha1⟩
  have hev : ∀ p : Polynomial (ClosedUnitBallSubring₁₂ l), (p.map (algebraMap (ClosedUnitBallSubring₁₂ l) (PadicAlgCl l))).eval a =
      algebraMap (ClosedUnitBallSubring₁₂ l) (PadicAlgCl l) (p.eval a') := by
    intro p
    rw [eval_map, ← eval₂_at_apply]; rfl
  have hres : A'.map (IsLocalRing.residue (ClosedUnitBallSubring₁₂ l)) = B'.map (IsLocalRing.residue (ClosedUnitBallSubring₁₂ l)) := by
    ext i j
    simp only [Matrix.map_apply]
    rw [← sub_eq_zero, ← map_sub, res_zero]
    exact hAB i j
  have h0 : A'.charpoly.eval a' = 0 := by
    have h := hev A'.charpoly
    rw [← cA, hroot] at h
    exact Subtype.ext h.symm
  have h1 : IsLocalRing.residue (ClosedUnitBallSubring₁₂ l) (B'.charpoly.eval a') = 0 := by
    rw [← eval₂_at_apply, ← eval_map, ← Matrix.charpoly_map, ← hres, Matrix.charpoly_map, eval_map,
      eval₂_at_apply, h0, map_zero]
  rw [res_zero] at h1
  rw [cB, hev]; exact h1

end FramedDeformation.PolynomialEvalCloseness
end
section

namespace FramedDeformation.PowerNearOne
open Polynomial FramedDeformation.UnitBallResidue FramedDeformation.IntegralRootCloseness FramedDeformation.PolynomialEvalCloseness
variable {l : ℕ} [Fact l.Prime]

theorem pow_near_core (m N₀ : ℕ) (A B : Matrix (Fin m) (Fin m) (PadicAlgCl l)) (hA : ∀ i j, ‖A i j‖ ≤ 1)
    (hAB : ∀ i j, ‖A i j - B i j‖ < 1) (hB : ∀ b ∈ B.charpoly.roots, ‖b ^ N₀ - 1‖ < 1) :
    ∀ a ∈ A.charpoly.roots, ‖a ^ N₀ - 1‖ < 1 := by
  intro a ha
  obtain ⟨ha1, hev⟩ := eval_close m A B hA hAB a ha
  have hsplit : (B.charpoly.roots.map fun b => X - C b).prod = B.charpoly :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic B)
      IsAlgClosed.card_roots_eq_natDegree
  rw [← hsplit, eval_multiset_prod, Multiset.map_map] at hev
  simp only [Function.comp_def, eval_sub, eval_X, eval_C] at hev
  obtain ⟨b, hb, hab⟩ := exists_close a _ hev
  have hb1 := norm_le_of_close ha1 hab
  let a' : ClosedUnitBallSubring₁₂ l := ⟨a, (mem_closedUnitBallSubring _).2 ha1⟩
  let b' : ClosedUnitBallSubring₁₂ l := ⟨b, (mem_closedUnitBallSubring _).2 hb1⟩
  have hr : IsLocalRing.residue (ClosedUnitBallSubring₁₂ l) a' = IsLocalRing.residue (ClosedUnitBallSubring₁₂ l) b' := by
    rw [← sub_eq_zero, ← map_sub, res_zero]; exact hab
  have hbn : IsLocalRing.residue (ClosedUnitBallSubring₁₂ l) (b' ^ N₀ - 1) = 0 := by
    rw [res_zero]; exact hB b hb
  have han : IsLocalRing.residue (ClosedUnitBallSubring₁₂ l) (a' ^ N₀ - 1) = 0 := by
    rw [map_sub, map_pow, hr, ← map_pow, ← map_sub]; exact hbn
  rw [res_zero] at han
  exact han

end FramedDeformation.PowerNearOne
end
section

open ChangeOfWeight IsLocalRing
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation
namespace ModuleScalarRestriction
open Classicality
section
variable {A B Δ : Type} [CommRing A] [CommRing B] [Monoid Δ]

def restrictScalarsAlong (g : A →+* B) (M : ProfiniteCoefficientModule B Δ) : ProfiniteCoefficientModule A Δ :=
  letI : Module A M.X := Module.compHom M.X g
  { X := M.X
    md := Module.compHom M.X g
    act :=
      { toFun := fun δ => { toFun := M.act δ, map_add' := map_add _, map_smul' := fun a v => (M.act δ).map_smul (g a) v }
        map_one' := by ext v; simp
        map_mul' := fun d d' => by ext v; simp }
    F := fun i =>
      { carrier := M.F i
        add_mem' := (M.F i).add_mem
        zero_mem' := (M.F i).zero_mem
        smul_mem' := fun a v hv => (M.F i).smul_mem (g a) hv }
    anti := fun i j hij v hv => M.anti hij hv
    stab := fun i δ v hv => M.stab i δ v hv
    fin := fun i => M.fin i }

theorem pow_map {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) (I : Ideal A) (J : Ideal B) (hIJ : ∀ a ∈ I, g a ∈ J)
    (k : ℕ) (r : A) (hr : r ∈ I ^ k) : g r ∈ J ^ k := by
  have h1 : Ideal.map g I ≤ J := Ideal.map_le_iff_le_comap.2 hIJ
  have h2 : g r ∈ (Ideal.map g I) ^ k := by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem g hr
  exact Ideal.pow_right_mono h1 k h2

theorem nilpotent_of_semilinear (g : A →+* B) (M : ProfiniteCoefficientModule A Δ) (N : ProfiniteCoefficientModule B Δ) (e : M.X →+ N.X) (he : ∀ a v, e (a • v) = g a • e v)
    (hF : ∀ i v, e v ∈ N.F i → v ∈ M.F i) (I : Ideal A) (J : Ideal B) (hIJ : ∀ a ∈ I, g a ∈ J) (h : IsTopologicallyNilpotentOn J N) : IsTopologicallyNilpotentOn I M := by
  intro i
  obtain ⟨k, hk⟩ := h i
  refine ⟨k, Submodule.smul_le.2 fun r hr v _ => hF i _ ?_⟩
  rw [he]
  exact hk (Submodule.smul_mem_smul (pow_map g I J hIJ k r hr) trivial)

theorem elementNilpotent_of_idealNilpotent (M : ProfiniteCoefficientModule A Δ) (I : Ideal A) (x : A) (hx : x ∈ I) (h : IsTopologicallyNilpotentOn I M) : NilpotentOnQuotients x M := by
  intro i
  obtain ⟨k, hk⟩ := h i
  exact ⟨k, fun v => hk (Submodule.smul_mem_smul (Ideal.pow_mem_pow hx k) trivial)⟩

theorem simpleModule_tr {Γ 𝒢 σ : Type} [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ) (g : A →+* B) (M : ProfiniteCoefficientModule A P.Δ) (N : ProfiniteCoefficientModule B P.Δ)
    (e : M.X ≃+ N.X) (he : ∀ a v, e (a • v) = g a • e v) (hact : ∀ δ v, e (M.act δ v) = N.act δ (e v))
    (hF : ∀ i v, v ∈ M.F i ↔ e v ∈ N.F i) (S : Submodule A M.X) (T : Submodule B N.X) (hST : ∀ v, v ∈ S ↔ e v ∈ T)
    (hS : ∀ δ, ∀ v ∈ S, M.act δ v ∈ S) (hT : ∀ δ, ∀ v ∈ T, N.act δ v ∈ T) (a : σ) (ϖ : A) (k : ℕ)
    (h : SmP P a (g ϖ) k (filteredSubmodule₂ N T hT)) : SmP P a ϖ k (filteredSubmodule₂ M S hS) := by
  obtain ⟨ψ0, h1, h2, h3⟩ := h
  let ψ : T →ₗ[B] T := ψ0
  have hs : ∀ a w, e.symm (g a • w) = a • e.symm w := fun a w => e.injective (by rw [he, e.apply_symm_apply, e.apply_symm_apply])
  let φ : S → T := fun v => ⟨e v, (hST v).1 v.2⟩
  have hφ : ∀ v, ((φ v : T) : N.X) = e v := fun v => rfl
  let ψ' : Module.End A S :=
    { toFun := fun v => ⟨e.symm (ψ (φ v)), by rw [hST, e.apply_symm_apply]; exact (ψ (φ v)).2⟩
      map_add' := fun v w => by
        apply Subtype.ext
        have : φ (v + w) = φ v + φ w := Subtype.ext (by simp [hφ])
        simp only [this, map_add, Submodule.coe_add]
      map_smul' := fun c v => by
        apply Subtype.ext
        have : φ (c • v) = g c • φ v := Subtype.ext (by simp [hφ, he])
        simp only [this, map_smul, Submodule.coe_smul, RingHom.id_apply, hs] }
  have hψ : ∀ v, e ((ψ' v : S) : M.X) = ((ψ (φ v) : T) : N.X) := fun v => e.apply_symm_apply _
  refine ⟨ψ', fun (v : S) => ?_, fun i (v : S) hv => ?_, fun x y hx hy hxy (v : S) => ?_⟩
  · apply Subtype.ext
    apply e.injective
    have := congrArg (fun w : T => (w : N.X)) (h1 (φ v))
    show e (M.act (P.t a) (v : M.X)) = e (ϖ ^ k • ((ψ' v : S) : M.X))
    rw [hact, he, map_pow, hψ]
    exact this
  · show ((ψ' v : S) : M.X) ∈ M.F i
    rw [hF, hψ]
    exact h2 i (φ v) ((hF i v).1 hv)
  · apply Subtype.ext
    apply e.injective
    have := congrArg (fun w : T => (w : N.X)) (h3 x y hx hy hxy (φ v))
    show e (M.act _ ((ψ' v : S) : M.X)) = e ((ψ' ⟨M.act _ (v : M.X), hS _ _ v.2⟩ : S) : M.X)
    rw [hact, hψ, hψ]
    refine this.trans ?_
    show ((ψ ⟨N.act _ (e v), _⟩ : T) : N.X) = _
    congr 2
    exact Subtype.ext (hact _ _).symm

theorem tenP_resS_act {O : Type} [CommRing O] [Algebra O A] [Algebra O B] {d : ℕ} (g : A →+* B)
    (hg : ∀ o, g (algebraMap O A o) = algebraMap O B o) (W₀ : Δ →* Matrix (Fin d) (Fin d) O) (N : ProfiniteCoefficientModule B Δ) (δ : Δ)
    (w : Fin d → N.X) : (tensorWithMatrixAction ((algebraMap O A).mapMatrix.toMonoidHom.comp W₀) (restrictScalarsAlong g N)).act δ w =
      (tensorWithMatrixAction ((algebraMap O B).mapMatrix.toMonoidHom.comp W₀) N).act δ w := by
  funext i
  change (∑ j, ((algebraMap O A).mapMatrix (W₀ δ) i j • ((restrictScalarsAlong g N).act δ ∘ₗ
      (LinearMap.proj j : (Fin d → (restrictScalarsAlong g N).X) →ₗ[A] (restrictScalarsAlong g N).X)))) w =
    (∑ j, ((algebraMap O B).mapMatrix (W₀ δ) i j • (N.act δ ∘ₗ (LinearMap.proj j : (Fin d → N.X) →ₗ[B] N.X)))) w
  rw [LinearMap.sum_apply]
  refine (LinearMap.sum_apply (R := A) _ _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
  show g ((algebraMap O A).mapMatrix (W₀ δ) i j) • N.act δ (w j) = (algebraMap O B).mapMatrix (W₀ δ) i j • N.act δ (w j)
  rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.map_apply, hg]
end
end ModuleScalarRestriction
end FramedDeformation
end
end
section

open Polynomial Finset

namespace FramedDeformation.NormProductLowerBound

variable {K : Type*} [NormedField K]

theorem exists_pos_lowerBound_of_finite {ι : Type*} [Finite ι] (f : ι → ℝ) (h : ∀ i, 0 < f i) : ∃ μ > 0, ∀ i, μ ≤ f i := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun i => (IsEmpty.false i).elim⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min f
    exact ⟨f i₀, h i₀, hi₀⟩

theorem evalDiff (p q : K[X]) (n : ℕ) (hp : p.natDegree < n) (hq : q.natDegree < n) (ε : ℝ)
    (h : ∀ i, ‖p.coeff i - q.coeff i‖ ≤ ε) (x : K) :
    ‖p.eval x - q.eval x‖ ≤ ∑ i ∈ range n, ε * ‖x‖ ^ i := by
  rw [eval_eq_sum_range' hp, eval_eq_sum_range' hq, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← sub_mul, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (h i) (by positivity)

theorem sumLe (n : ℕ) (ε r T : ℝ) (hε : 0 ≤ ε) (hr0 : 0 ≤ r) (hr : r ≤ T) (hT : 1 ≤ T) :
    ∑ i ∈ range n, ε * r ^ i ≤ n * (ε * T ^ n) := by
  have : ∀ i ∈ range n, ε * r ^ i ≤ ε * T ^ n := fun i hi => by
    apply mul_le_mul_of_nonneg_left _ hε
    calc r ^ i ≤ T ^ i := pow_le_pow_left₀ hr0 hr i
      _ ≤ T ^ n := pow_le_pow_right₀ hT (le_of_lt (mem_range.1 hi))
  calc ∑ i ∈ range n, ε * r ^ i ≤ ∑ i ∈ range n, ε * T ^ n := Finset.sum_le_sum this
    _ = n * (ε * T ^ n) := by rw [sum_const, card_range, nsmul_eq_mul]

theorem cauchyLe (p : K[X]) (hp : p.Monic) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i, ‖p.coeff i‖ ≤ C) :
    (cauchyBound p : ℝ) ≤ C + 1 := by
  have h1 : (Finset.range p.natDegree).sup (fun i => ‖p.coeff i‖₊) ≤ C.toNNReal :=
    Finset.sup_le fun i _ => (Real.le_toNNReal_iff_coe_le hC).2 (by rw [coe_nnnorm]; exact h i)
  have h2 := NNReal.coe_le_coe.2 h1
  rw [Real.coe_toNNReal _ hC] at h2
  unfold cauchyBound
  rw [hp.leadingCoeff, nnnorm_one, div_one]
  push_cast
  linarith

theorem coeffBd (p : K[X]) : ∃ C, 0 ≤ C ∧ ∀ i, ‖p.coeff i‖ ≤ C := by
  refine ⟨∑ i ∈ p.support, ‖p.coeff i‖, sum_nonneg fun _ _ => norm_nonneg _, fun i => ?_⟩
  by_cases hi : i ∈ p.support
  · exact single_le_sum (f := fun i => ‖p.coeff i‖) (fun _ _ => norm_nonneg _) hi
  · rw [notMem_support_iff.1 hi, norm_zero]; exact sum_nonneg fun _ _ => norm_nonneg _

theorem finProd {m : ℕ} (z : K) (lam : Fin m → K) (d : ℝ) (hd : 0 ≤ d) (h : ∀ a, d ≤ ‖z - lam a‖) :
    d ^ m ≤ ‖∏ a, (z - lam a)‖ := by
  rw [norm_prod]
  calc d ^ m = ∏ _a : Fin m, d := by rw [prod_const, card_univ, Fintype.card_fin]
    _ ≤ ∏ a, ‖z - lam a‖ := prod_le_prod₀ (fun _ _ => hd) fun a _ => h a

end FramedDeformation.NormProductLowerBound
end
section

open LocalLiftingRing AutomorphyLiftingStatement

noncomputable section
namespace FramedDeformation.HenselRootLifting
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem norm_sub_le_of {x y z : Ql l} {c : ℝ} (h1 : ‖x - y‖ ≤ c) (h2 : ‖y - z‖ ≤ c) : ‖x - z‖ ≤ c := by
  have : x - z = (x - y) + (y - z) := by ring
  rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)

theorem norm_eq_of_lt {x y : Ql l} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have hx : x = (x - y) + y := by ring
  rw [hx, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne, max_eq_right h.le]

theorem eval_coe (f : Polynomial (OE E)) (y : OE E) :
    (f.map (OE E).subtype).eval (y : Ql l) = ((f.eval y : OE E) : Ql l) := by
  rw [Polynomial.eval_map]; exact Polynomial.eval₂_at_apply (OE E).subtype y

theorem hens (fd : FiniteDimensional ℚ_[l] E) (f : Polynomial (OE E)) (a : OE E)
    (h : ‖((f.eval a : OE E) : Ql l)‖ < ‖((f.derivative.eval a : OE E) : Ql l)‖ ^ 2) :
    ∃ b : OE E, f.eval b = 0 ∧ ‖((b - a : OE E) : Ql l)‖ < ‖((f.derivative.eval a : OE E) : Ql l)‖ := by
  set c := ‖((f.derivative.eval a : OE E) : Ql l)‖ with hc
  set e := ‖((f.eval a : OE E) : Ql l)‖ with he
  have e0 : 0 ≤ e := norm_nonneg _
  have c1 : c ≤ 1 := nle _
  have c0 : 0 < c := by
    by_contra hh
    have : c = 0 := le_antisymm (not_lt.1 hh) (norm_nonneg _)
    rw [this] at h; nlinarith
  set ρ := e / c with hρ
  have ρc : ρ < c := by rw [hρ, div_lt_iff₀ c0]; nlinarith
  set K : Set (Ql l) := (OE E : Set (Ql l)) ∩ Metric.closedBall (a : Ql l) ρ with hK
  have hKc : IsCompact K := (isCompact_coefficientRing fd).inter_right Metric.isClosed_closedBall
  have ha : (a : Ql l) ∈ K := ⟨a.2, Metric.mem_closedBall_self (div_nonneg e0 c0.le)⟩
  have hcont : Continuous fun x : Ql l => ‖(f.map (OE E).subtype).eval x‖ :=
    continuous_norm.comp (Polynomial.continuous _)
  obtain ⟨x, hxK, hmin⟩ := hKc.exists_isMinOn ⟨_, ha⟩ hcont.continuousOn
  obtain ⟨hxO, hxb⟩ := hxK
  set y : OE E := ⟨x, hxO⟩ with hy
  have hyx : (y : Ql l) = x := rfl
  have hya : ‖((y - a : OE E) : Ql l)‖ ≤ ρ := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hxb; simpa [hyx] using hxb
  have hmin' : ∀ z : OE E, ‖((z - a : OE E) : Ql l)‖ ≤ ρ →
      ‖((f.eval y : OE E) : Ql l)‖ ≤ ‖((f.eval z : OE E) : Ql l)‖ := by
    intro z hz
    have hzK : (z : Ql l) ∈ K := ⟨z.2, by rw [Metric.mem_closedBall, dist_eq_norm]; simpa using hz⟩
    have h1 : ‖(f.map (OE E).subtype).eval x‖ ≤ ‖(f.map (OE E).subtype).eval (z : Ql l)‖ := hmin hzK
    rwa [← hyx, eval_coe, eval_coe] at h1
  obtain ⟨z, hz⟩ := Polynomial.evalSubFactor f.derivative y a
  have hd : ‖((f.derivative.eval y : OE E) : Ql l)‖ = c := by
    apply norm_eq_of_lt
    have : ((f.derivative.eval y : OE E) : Ql l) - ((f.derivative.eval a : OE E) : Ql l) =
        ((z * (y - a) : OE E) : Ql l) := by rw [← hz]; push_cast; ring
    rw [this, Subring.coe_mul, norm_mul]
    calc ‖(z : Ql l)‖ * ‖((y - a : OE E) : Ql l)‖ ≤ 1 * ρ := mul_le_mul (nle z) hya (norm_nonneg _) zero_le_one
      _ < c := by rw [one_mul]; exact ρc
  set u := f.eval y with hu
  set d := f.derivative.eval y with hdd
  have hue : ‖(u : Ql l)‖ ≤ e :=
    hmin' a (by rw [sub_self, ZeroMemClass.coe_zero, norm_zero]; exact div_nonneg e0 c0.le)
  have hd0 : (d : Ql l) ≠ 0 := by rw [← norm_pos_iff, hd]; exact c0
  have hec : e ≤ c := by nlinarith
  obtain ⟨q, hq⟩ := dvd_of_norm (a := d) (b := u) hd0 (by rw [hd]; exact hue.trans hec)
  have hqn : ‖(q : Ql l)‖ * c = ‖(u : Ql l)‖ := by rw [hq, Subring.coe_mul, norm_mul, hd, mul_comm]
  have hqρ : ‖(q : Ql l)‖ ≤ ρ := by rw [hρ, le_div_iff₀ c0, hqn]; exact hue
  have hy' : ‖((y - q - a : OE E) : Ql l)‖ ≤ ρ := by
    have : ((y - q - a : OE E) : Ql l) = ((y - a : OE E) : Ql l) + -(q : Ql l) := by push_cast; ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hya (by rw [norm_neg]; exact hqρ))
  have hm := hmin' _ hy'
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion f y (-q)
  have hfy : f.eval (y - q) = k * q ^ 2 := by
    have e1 : y - q = y + -q := sub_eq_add_neg y q
    rw [e1, hk, ← hu, ← hdd, hq]; ring
  rw [hfy, Subring.coe_mul, norm_mul, SubmonoidClass.coe_pow, norm_pow] at hm
  have hm2 : ‖(u : Ql l)‖ ≤ ‖(q : Ql l)‖ ^ 2 :=
    hm.trans (by nlinarith [nle k, sq_nonneg ‖(q : Ql l)‖, norm_nonneg (k : Ql l)])
  refine ⟨y, ?_, lt_of_le_of_lt hya ρc⟩
  by_contra hu0
  have hun : 0 < ‖(u : Ql l)‖ := norm_pos_iff.2 (by intro h0; exact hu0 (Subtype.ext h0))
  have h3 : ‖(u : Ql l)‖ * c ^ 2 ≤ ‖(u : Ql l)‖ ^ 2 := by
    rw [← hqn]; nlinarith [norm_nonneg (q : Ql l)]
  have : c ^ 2 ≤ ‖(u : Ql l)‖ := by nlinarith
  linarith
end FramedDeformation.HenselRootLifting
end
end
section

open LocalLiftingRing AutomorphyLiftingStatement Polynomial

noncomputable section
namespace FramedDeformation.PolynomialSplittingHensel
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem deriv_eval (t : Fin m → OE E) (i : Fin m) :
    (∏ j, (X - C (t j))).derivative.eval (t i) = ∏ j ∈ Finset.univ.erase i, (t i - t j) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun j => X - C (t j)) (Finset.mem_univ i)]
  simp [Polynomial.eval_prod]

theorem eval_root (t : Fin m → OE E) (i : Fin m) : (∏ j, (X - C (t j))).eval (t i) = 0 := by
  rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem norm_prod_coe (s : Finset (Fin m)) (v : Fin m → OE E) :
    ‖((∏ j ∈ s, v j : OE E) : Ql l)‖ = ∏ j ∈ s, ‖(v j : Ql l)‖ := by
  rw [← norm_prod]; congr 1; push_cast; rfl

theorem lower (t : Fin m → OE E) (d : ℝ) (hd : 0 ≤ d)
    (hsep : ∀ i j, i ≠ j → d ≤ ‖((t i - t j : OE E) : Ql l)‖) (i : Fin m) :
    d ^ (m - 1) ≤ ‖((∏ j ∈ Finset.univ.erase i, (t i - t j) : OE E) : Ql l)‖ := by
  rw [norm_prod_coe]
  have hc : (Finset.univ.erase i).card = m - 1 := by simp
  rw [← hc]
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => hd) (fun j hj => hsep i j (Finset.ne_of_mem_erase hj).symm)

theorem upper (t : Fin m → OE E) (i j : Fin m) (hij : i ≠ j) :
    ‖((∏ k ∈ Finset.univ.erase i, (t i - t k) : OE E) : Ql l)‖ ≤ ‖((t i - t j : OE E) : Ql l)‖ := by
  rw [norm_prod_coe]
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase _ _ hj]
  calc ‖((t i - t j : OE E) : Ql l)‖ * ∏ k ∈ (Finset.univ.erase i).erase j, ‖((t i - t k : OE E) : Ql l)‖
      ≤ ‖((t i - t j : OE E) : Ql l)‖ * 1 := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => nle _)
    _ = _ := mul_one _

theorem split (fd : FiniteDimensional ℚ_[l] E) (f : (OE E)[X]) (hf : f.Monic) (hdeg : f.natDegree = m)
    (t : Fin m → OE E) (d ε : ℝ) (hd0 : 0 ≤ d) (hsep : ∀ i j, i ≠ j → d ≤ ‖((t i - t j : OE E) : Ql l)‖)
    (hε : ε < d ^ (2 * (m - 1))) (hε' : ε < d ^ (m - 1))
    (h0 : ∀ i, ‖((f.eval (t i) : OE E) : Ql l) - (((∏ j, (X - C (t j))).eval (t i) : OE E) : Ql l)‖ ≤ ε)
    (h1 : ∀ i, ‖((f.derivative.eval (t i) : OE E) : Ql l) -
      (((∏ j, (X - C (t j))).derivative.eval (t i) : OE E) : Ql l)‖ ≤ ε) :
    ∃ b : Fin m → OE E, Function.Injective b ∧ f = ∏ i, (X - C (b i)) := by
  have hb : ∀ i, ∃ b : OE E, f.eval b = 0 ∧ ∀ j, j ≠ i →
      ‖((b - t i : OE E) : Ql l)‖ < ‖((t i - t j : OE E) : Ql l)‖ := by
    intro i
    have hlo := lower t d hd0 hsep i
    have hc : ‖((f.derivative.eval (t i) : OE E) : Ql l)‖ =
        ‖((∏ j ∈ Finset.univ.erase i, (t i - t j) : OE E) : Ql l)‖ := by
      apply FramedDeformation.HenselRootLifting.norm_eq_of_lt
      have := h1 i; rw [deriv_eval] at this
      exact lt_of_le_of_lt this (lt_of_lt_of_le hε' hlo)
    have hh : ‖((f.eval (t i) : OE E) : Ql l)‖ < ‖((f.derivative.eval (t i) : OE E) : Ql l)‖ ^ 2 := by
      have := h0 i; rw [eval_root, ZeroMemClass.coe_zero, sub_zero] at this
      rw [hc]
      calc _ ≤ ε := this
        _ < d ^ (2 * (m - 1)) := hε
        _ = (d ^ (m - 1)) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (pow_nonneg hd0 _) hlo 2
    obtain ⟨b, hb0, hbn⟩ := FramedDeformation.HenselRootLifting.hens fd f (t i) hh
    exact ⟨b, hb0, fun j hj => lt_of_lt_of_le (hc ▸ hbn) (upper t i j hj.symm)⟩
  choose b hb0 hbn using hb
  have hinj : Function.Injective b := by
    intro i j hij
    by_contra hne
    have e1 : ((t i - t j : OE E) : Ql l) = -((b i - t i : OE E) : Ql l) + ((b j - t j : OE E) : Ql l) := by
      rw [hij]; push_cast; ring
    have h2 : ‖((b j - t j : OE E) : Ql l)‖ < ‖((t i - t j : OE E) : Ql l)‖ := by
      have e2 : ‖((t j - t i : OE E) : Ql l)‖ = ‖((t i - t j : OE E) : Ql l)‖ := by
        rw [← norm_neg]; congr 1; push_cast; ring
      exact e2 ▸ hbn j i hne
    have h3 := LocalLiftingRing.norm_add_lt_of_lt_of_lt₂ (by rw [norm_neg]; exact hbn i j (Ne.symm hne)) h2
    rw [← e1] at h3; exact lt_irrefl _ h3
  refine ⟨b, hinj, ?_⟩
  have hnd : (Finset.univ.val.map b).Nodup := Multiset.Nodup.map hinj Finset.univ.nodup
  have hle : Finset.univ.val.map b ≤ f.roots := (Multiset.le_iff_subset hnd).2 (fun x hx => by
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
    exact (Polynomial.mem_roots hf.ne_zero).2 (hb0 i))
  have hcard : f.roots.card ≤ (Finset.univ.val.map b).card := by
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin, ← hdeg]
    exact Polynomial.card_roots' f
  have heq := Multiset.eq_of_le_of_card_le hle hcard
  have hpr := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hf
    (by rw [← heq, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin, hdeg])
  rw [← hpr, ← heq, Multiset.map_map]; rfl

end FramedDeformation.PolynomialSplittingHensel
end
end
section

open scoped Matrix

namespace FramedDeformation.MatrixEntryMembership
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

def EntIn (I : Ideal R) (j : ℕ) (X : Matrix ι ι R) : Prop := ∀ a b, X a b ∈ I ^ j

theorem entIn_mul {I : Ideal R} {j j' : ℕ} {X Y : Matrix ι ι R} (hX : EntIn I j X)
    (hY : EntIn I j' Y) : EntIn I (j + j') (X * Y) := by
  intro a b
  rw [Matrix.mul_apply, pow_add]
  exact Ideal.sum_mem _ fun c _ => Ideal.mul_mem_mul (hX a c) (hY c b)

theorem entIn_mono {I : Ideal R} {j j' : ℕ} {X : Matrix ι ι R} (h : j' ≤ j) (hX : EntIn I j X) :
    EntIn I j' X := fun a b => Ideal.pow_le_pow_right h (hX a b)

theorem entIn_pow {I : Ideal R} {j : ℕ} {X : Matrix ι ι R} (hX : EntIn I j X) :
    ∀ k : ℕ, EntIn I ((k + 1) * j) (X ^ (k + 1)) := by
  intro k
  induction k with
  | zero => simpa using hX
  | succ k ih =>
    rw [pow_succ, show (k + 1 + 1) * j = (k + 1) * j + j by ring]
    exact entIn_mul ih hX

theorem binom (X : Matrix ι ι R) (p : ℕ) :
    (1 + X) ^ p - 1 = ∑ k ∈ Finset.range p, X ^ (k + 1) * ((p.choose (k + 1) : ℕ) : Matrix ι ι R) := by
  rw [add_comm, (Commute.one_right X).add_pow, Finset.sum_range_succ']
  simp

theorem entry_natCast (M : Matrix ι ι R) (c : ℕ) (a b : ι) :
    (M * (c : Matrix ι ι R)) a b = M a b * c := by
  rw [show (c : Matrix ι ι R) = Matrix.diagonal fun _ => (c : R) from rfl, Matrix.mul_diagonal]

theorem step {I : Ideal R} {j p : ℕ} {X : Matrix ι ι R} (hj : 1 ≤ j) (hp : (p : R) ∈ I)
    (hX : EntIn I j X) : EntIn I (j + 1) ((1 + X) ^ p - 1) := by
  intro a b
  rw [binom, Matrix.sum_apply]
  refine Ideal.sum_mem _ fun k _ => ?_
  rw [entry_natCast]
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    rw [zero_add, pow_one, Nat.choose_one_right, pow_succ]
    exact Ideal.mul_mem_mul (hX a b) hp
  · refine Ideal.mul_mem_right _ _ ?_
    refine entIn_mono ?_ (entIn_pow hX k) a b
    nlinarith

theorem iter {I : Ideal R} {p : ℕ} {X : Matrix ι ι R} (hp : (p : R) ∈ I) (hX : EntIn I 1 X) :
    ∀ a : ℕ, EntIn I (a + 1) ((1 + X) ^ (p ^ a) - 1) := by
  intro a
  induction a with
  | zero => simpa using hX
  | succ a ih =>
    have e : (1 + X) ^ (p ^ (a + 1)) = (1 + ((1 + X) ^ (p ^ a) - 1)) ^ p := by
      rw [add_sub_cancel, pow_succ, pow_mul]
    rw [e]
    exact step (by omega) hp ih

end FramedDeformation.MatrixEntryMembership
end
