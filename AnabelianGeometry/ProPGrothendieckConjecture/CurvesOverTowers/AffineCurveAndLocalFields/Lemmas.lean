import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.PrincipalIdeals
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.FiniteOrbitCyclicClasses
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicReduction.IrreducibleReduction

namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Topology
variable {p l : ℕ} [hp : Fact p.Prime] {σ γ : padicAbsGaloisGroup p}
theorem mem_padicInertiaSubgroup_iff_fixes_rootsOfUnity : σ ∈ padicInertiaSubgroup p ↔ ∀ (a : Qb p) m, ¬ p ∣ m → a ^ m = 1 → σ a = a := by
  refine ⟨fun h a m n e => padicInertiaSubgroup_fix_K0 ⟨σ, h⟩ a (IntermediateField.subset_adjoin _ _ ⟨m, Nat.pos_of_ne_zero (by rintro rfl; simp at n), n, e⟩), fun h => (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x m => ?_⟩
  induction m using IntermediateField.adjoin_induction with
  | mem x o => exact let ⟨m, _, n, e⟩ := o; h x m n e
  | algebraMap c => exact σ.commutes c
  | add _ _ _ _ a b => rw [map_add, a, b]
  | inv _ _ a => rw [map_inv₀, a]
  | mul _ _ _ _ a b => rw [map_mul, a, b]
theorem exists_rootOfUnity_apply_root_eq_mul {x y : Qb p} {m : ℕ} (m0 : m ≠ 0) (x0 : x ≠ 0) (f : σ x = x) (e : y ^ m = x) : y ≠ 0 ∧ ∃ ω, ω ^ m = 1 ∧ σ y = ω * y :=
  have y0 : y ≠ 0 := by rintro rfl; exact x0 (by rw [← e, zero_pow m0])
  ⟨y0, σ y / y, by rw [div_pow, ← map_pow, e, f, div_self x0], (div_mul_cancel₀ _ y0).symm⟩
theorem prime_cast_padicAlgClosure_ne_zero : (p : Qb p) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
variable (hl : l.Prime) (ne : l ≠ p)
include hl ne
theorem not_prime_dvd_other_prime_pow (k : ℕ) : ¬ p ∣ l ^ k := fun d => ne ((Nat.prime_dvd_prime_iff_eq hp.out hl).1 (hp.out.dvd_of_dvd_pow d)).symm
omit hl ne
end ProPGrothendieck.CurvesOverTowers
