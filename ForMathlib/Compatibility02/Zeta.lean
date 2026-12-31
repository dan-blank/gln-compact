import ForMathlib.Compatibility02.Lemmas

namespace GeneralLemmas

instance isBotZeroClass_pi {ι : Type*} {α : ι → Type*} [∀ i, LE (α i)] [∀ i, Zero (α i)]
    [∀ i, IsBotZeroClass (α i)] : IsBotZeroClass (∀ i, α i) := ⟨fun _ _ => zero_le⟩

@[scoped simp] theorem single_apply_eq_zero {ι : Type*} {M : ι → Type*} [DecidableEq ι]
    [∀ i, Zero (M i)] {i j : ι} {x : M i} : Pi.single i x j = 0 ↔ j = i → x = 0 := by
  rcases eq_or_ne j i with rfl | ij
  · simp
  · simp [ij]

theorem indicator_le_self {α M : Type*} [Preorder M] [Zero M] [IsBotZeroClass M] (s : Set α)
    (f : α → M) : s.indicator f ≤ f := Set.indicator_le_self' fun _ _ => zero_le

scoped macro "lia" " [" ts:term,* "]" : tactic => do
  let facts ← ts.getElems.mapM fun t => `(tactic| have := $t)
  `(tactic| ($[$facts];*; first | omega | lia))

theorem pow_sub_one_dvd_pow_sub_one_iff {a b c : ℕ} (ha : 1 < a) :
    a ^ b - 1 ∣ a ^ c - 1 ↔ b ∣ c := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.pow_sub_one_mod_pow_sub_one, Nat.sub_eq_zero_iff_le,
    ← pow_zero a, Nat.pow_le_pow_iff_right ha, Nat.le_zero, Nat.dvd_iff_mod_eq_zero]

section
open MeasureTheory Real Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_comp_exp (g : ℝ → E) : ∫ x, exp x • g (exp x) = ∫ y in Ioi 0, g y := by
  symm
  rw [← range_exp, ← image_univ]
  simpa using integral_image_eq_integral_abs_deriv_smul .univ
    (fun x _ ↦ (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn g

theorem integrable_comp_exp (g : ℝ → E) :
    Integrable (fun x ↦ exp x • g (exp x)) ↔ IntegrableOn g (Ioi 0) := by
  rw [← integrableOn_univ, ← range_exp, ← image_univ]
  symm
  simpa using integrableOn_image_iff_integrableOn_abs_deriv_smul
    .univ (fun x _ ↦ (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn g

theorem measure_lt_top_of_finite {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    {s : Set α} (hs : s.Finite) : μ s < ⊤ := by
  rw [← s.biUnion_of_singleton]
  exact measure_biUnion_lt_top hs fun _ _ ↦ measure_singleton_lt_top

end

section
variable {k G V : Type*} [Group G] [Semiring k] [AddCommMonoid V] [Module k V]

def vectorStabilizer (ρ : Representation k G V) (v : V) : Subgroup G where
  carrier := {g : G | ρ g v = v}
  mul_mem' {a b} (ha : ρ a v = v) (hb : ρ b v = v) := by
    show ρ (a * b) v = v
    rw [map_mul, Module.End.mul_apply, hb, ha]
  one_mem' := by simp
  inv_mem' {g} (hg : ρ g v = v) := by
    show ρ g⁻¹ v = v
    rw [← hg, Representation.inv_self_apply, hg]

@[simp] theorem mem_vectorStabilizer {ρ : Representation k G V} {v : V} {g : G} :
    g ∈ vectorStabilizer ρ v ↔ ρ g v = v := Iff.rfl

end

open Ideal MulAction
open scoped Pointwise

theorem mem_inertia {R G : Type*} [Ring R] [Group G] [MulAction G R] {I : Ideal R} {σ : G} :
    σ ∈ I.inertia G ↔ ∀ x, σ • x - x ∈ I := Iff.rfl

variable {R S G G' : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [Group G] [Group G'] [MulSemiringAction G S] [MulSemiringAction G' R]
  (f : G →* G') (H : Subgroup G) [Finite H] [Algebra.IsInvariant R S H]
  (p : Ideal R) (q : Ideal S) [q.LiesOver p] [q.IsPrime]

end GeneralLemmas
