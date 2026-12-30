import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Valuation.Integral

namespace Abc.Galois

section Jacobian
variable {Ω : Type} [Field Ω]

def pointwiseFixer (S : Set Ω) : Subgroup (RingAut Ω) where
  carrier := {g | ∀ z ∈ S, g z = z}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb z hz := by
    show a (b z) = z
    rw [hb z hz, ha z hz]
  inv_mem' {a} ha z hz := by
    show a.symm z = z
    rw [RingEquiv.symm_apply_eq, ha z hz]

end Jacobian

abbrev AlgNumbers := AlgebraicClosure ℚ

abbrev AlgNumberField := IntermediateField ℚ AlgNumbers

noncomputable abbrev AbsGalois (k : AlgNumberField) := pointwiseFixer (k : Set AlgNumbers)

def IsFrobeniusPower {p : ℕ} [Fact p.Prime] (e : AlgNumbers →+* PadicAlgCl p) (q : ℕ)
    (g : RingAut AlgNumbers) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (g z - z ^ q)‖ < 1

def IsInertiaAbove (m : ℕ) (g : RingAut AlgNumbers) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (e : AlgNumbers →+* PadicAlgCl p), m < p ∧ IsFrobeniusPower e 1 g

end Abc.Galois

namespace Abc.Galois

variable {p : ℕ} [Fact p.Prime]

instance isAlgClosure_algNumbers : IsAlgClosure ℚ AlgNumbers := by
  convert AlgebraicClosure.instIsAlgClosure ℚ
  all_goals first | rfl | exact Subsingleton.elim _ _

instance isGalois_algNumbers : IsGalois ℚ AlgNumbers := IsAlgClosure.isGalois ℚ AlgNumbers

end Abc.Galois
