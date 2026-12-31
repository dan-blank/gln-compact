import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.KummerMatching.ConstantSubfield
import AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.Clauses
import AnabelianGeometry.Foundations.Curves.ConstantExtension.Defs02
import AnabelianGeometry.Foundations.LFunctions.CharacterSums.ExactRoots
import AnabelianGeometry.Foundations.Valuations.TowerPlaces.ValuationExtension

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PadicSections
namespace G
namespace ConstantExtensionLift

open HE HR

section Lift

variable {A Lb E : Type} [Field A] [Field Lb] [Field E] (j : Lb →+* E)

def lift (f : A →+* E) (h : ∀ x, f x ∈ j.fieldRange) : A →+* Lb :=
  (j.rangeRestrictFieldEquiv.symm : j.fieldRange →+* Lb).comp (f.codRestrict j.fieldRange h)

theorem lift_spec (f : A →+* E) (h : ∀ x, f x ∈ j.fieldRange) (x : A) : j (lift j f h x) = f x := by
  have h1 := congrArg Subtype.val (j.rangeRestrictFieldEquiv.apply_symm_apply (f.codRestrict j.fieldRange h x))
  exact h1

end Lift

section Const

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP (HE.Cl K) p]

theorem kF_le : kF (K := K) p ≤ ConstantSubfieldAlgClosed.kSub (F := K) p :=
  Subfield.closure_le.2 (fun _ hx => hx)

theorem mem_kSet (c : kF (K := K) p) : (c : HE.Cl K) ∈ HE.kSet (K := K) p := kF_le p c.2

omit [CharP (HE.Cl K) p] in
theorem val_const (w : ValuationSubring (HE.Cl K)) {c : HE.Cl K} (hc : c ∈ HE.kSet (K := K) p)
    (h0 : c ≠ 0) : w.valuation c = 1 := by
  obtain ⟨n, hn, h⟩ := hc
  have h2 : 2 ≤ p ^ n := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (by omega) p)
  have h1 : c ^ (p ^ n - 1) = 1 := by
    have : c ^ (p ^ n - 1) * c = 1 * c := by rw [← pow_succ, Nat.sub_add_cancel (by omega), h, one_mul]
    exact mul_right_cancel₀ h0 this
  have : w.valuation c ^ (p ^ n - 1) = 1 := by rw [← map_pow, h1, map_one]
  exact (pow_eq_one_iff.1 this).resolve_right (by omega)

theorem eq_of_close (w : ValuationSubring (HE.Cl K)) {c c' : HE.Cl K} (hc : c ∈ HE.kSet (K := K) p)
    (hc' : c' ∈ HE.kSet (K := K) p) (h : w.valuation (c - c') < 1) : c = c' := by
  by_contra hne
  have hm : c - c' ∈ HE.kSet (K := K) p := by
    have := (ConstantSubfieldAlgClosed.kSub (F := K) p).sub_mem hc hc'
    exact this
  rw [val_const p w hm (sub_ne_zero.2 hne)] at h
  exact lt_irrefl _ h

end Const

section Data

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP (HE.Cl K) p] (X : AffineCurveCorrespondences.Cv K)
  (Lb : Type) [Field Lb] [Algebra (kF (K := K) p) Lb] [Algebra Lb (HE.Cl K)]

omit [CharP (HE.Cl K) p] in
theorem stab (hR : (algebraMap Lb (HE.Cl K)).fieldRange =
      Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p))
    (e : HE.Cl K ≃+* HE.Cl K) (he1 : ∀ y ∈ X.F, e y = y)
    (he2 : ∀ c ∈ HE.kSet (K := K) p, e c ∈ HE.kSet (K := K) p) (x : Lb) :
    e (algebraMap Lb (HE.Cl K) x) ∈ (algebraMap Lb (HE.Cl K)).fieldRange := by
  have hx : algebraMap Lb (HE.Cl K) x ∈ (algebraMap Lb (HE.Cl K)).fieldRange := ⟨x, rfl⟩
  rw [hR] at hx ⊢
  have hle : Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p) ≤
      (Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p)).comap e.toRingHom := by
    refine Subfield.closure_le.2 ?_
    rintro y (hy | hy)
    · rw [SetLike.mem_coe, Subfield.mem_comap, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, he1 y hy]
      exact Subfield.subset_closure (Or.inl hy)
    · exact Subfield.subset_closure (Or.inr (he2 y hy))
  exact hle hx

omit [Fact p.Prime] [CharP (HE.Cl K) p] in
theorem mem_fieldRange_compositum (hR : (algebraMap Lb (HE.Cl K)).fieldRange =
      Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p)) {y : HE.Cl K} (hy : y ∈ X.F) :
    y ∈ (algebraMap Lb (HE.Cl K)).fieldRange := by
  rw [hR]; exact Subfield.subset_closure (Or.inl hy)

def psi (hR : (algebraMap Lb (HE.Cl K)).fieldRange =
      Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p)) : X.F →+* Lb :=
  lift (algebraMap Lb (HE.Cl K)) (algebraMap X.F (HE.Cl K)) (fun x => mem_fieldRange_compositum p X Lb hR x.2)

end Data

section BrD

open Polynomial

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP (HE.Cl K) p] (X : AffineCurveCorrespondences.Cv K)
  (Lb : Type) [Field Lb] [Algebra (kF (K := K) p) Lb] [Algebra Lb (HE.Cl K)]
  {k L : Type} [Field k] [Finite k] [CharP k p] [Field L] [Algebra k L]
  (ι : kF (K := K) p ≃+* AlgebraicClosure k)

theorem const_mem (φ : L →+* HE.Cl K) (c : k) : φ (algebraMap k L c) ∈ HE.kSet (K := K) p := by
  haveI := Fintype.ofFinite k
  obtain ⟨n, hp, hn⟩ := FiniteField.card k p
  refine ⟨n, n.2, ?_⟩
  rw [← map_pow, ← map_pow, ← hn, FiniteField.pow_card]

end BrD

end ConstantExtensionLift
end G
end PadicSections
