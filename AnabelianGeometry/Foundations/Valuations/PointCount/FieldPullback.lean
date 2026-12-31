import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.KummerMatching.ConstantSubfield
import AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.Clauses
import AnabelianGeometry.Foundations.Curves.ConstantExtension.Defs02
import AnabelianGeometry.Foundations.Assembly.KummerReduction.Reduction
import AnabelianGeometry.Foundations.FundamentalGroups.AffineTowerLinear.Defs
import AnabelianGeometry.Foundations.Valuations.TowerPlaces.ValuationExtension

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PadicSections
namespace G
namespace ConstantExtensionLift

open HE HR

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

end ConstantExtensionLift
end G
end PadicSections
