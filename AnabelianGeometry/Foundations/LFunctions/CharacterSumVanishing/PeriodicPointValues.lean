import Mathlib
import AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.ConstantFunctions
import AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.RiemannRoch
import AnabelianGeometry.Foundations.Ordinarity.Automorphisms.CanonicalClassInvariant

noncomputable section

namespace PadicSections
namespace G
namespace FiniteOrbitPeriodicity

open B V Function

theorem periodic_of_finite {α : Type*} {f : α → α} (hf : Injective f) {S : Set α} (hS : S.Finite)
    (hfS : ∀ y ∈ S, f y ∈ S) {x : α} (hx : x ∈ S) : x ∈ periodicPts f := by
  have hmem : ∀ n : ℕ, f^[n] x ∈ S := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [iterate_succ_apply']; exact hfS _ ih
  obtain ⟨m, n, hmn, he⟩ := hS.exists_lt_map_eq_of_forall_mem hmem
  refine ⟨n - m, by omega, ?_⟩
  have h1 : f^[m] (f^[n - m] x) = f^[m] x := by
    rw [← iterate_add_apply, show m + (n - m) = n by omega]; exact he.symm
  exact (hf.iterate m) h1

structure FrobeniusTwistData₂ (kb F : Type) [Field kb] [IsAlgClosed kb] [Field F] [Algebra kb F] where
  s : ConstantPreservingAut₃ kb F
  Q : ℕ
  hQ2 : 2 ≤ Q
  hQ0 : (Q : kb) = 0
  frob : ∀ a : kb, s.σ (algebraMap kb F a) = algebraMap kb F a ^ Q
  add_pow_frobenius : ∀ a b : kb, (a + b) ^ Q = a ^ Q + b ^ Q
  fin : IsFunField kb F
  g : ℕ
  gen : IsGenus kb F g
  T : Finset (HPlace kb F)
  Tst : ∀ V, HPlace.push s V ∈ T ↔ V ∈ T
  orbit_finite₂ : ∀ x : F, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite
  W0 : HPlace kb F
  hW0 : W0 ∈ T

variable {kb F : Type} [Field kb] [IsAlgClosed kb] [Field F] [Algebra kb F] (X : FrobeniusTwistData₂ kb F)

namespace FrobeniusTwistData₂

theorem T_periodic {W : HPlace kb F} (hW : W ∈ X.T) : W ∈ periodicPts (HPlace.push X.s) :=
  periodic_of_finite (HPlace.push_injective X.s) X.T.finite_toSet (fun y hy => (X.Tst y).2 hy) hW

def d : ℕ := minimalPeriod (HPlace.push X.s) X.W0

theorem d_pos : 0 < X.d := minimalPeriod_pos_of_mem_periodicPts (X.T_periodic X.hW0)

end FrobeniusTwistData₂

end FiniteOrbitPeriodicity
end G
end PadicSections
