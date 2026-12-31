import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part09
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.O
open Filter ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.M Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
theorem eventually_not_pow_dvd_add_pow_mul {A B : ℤ_[p]} (h : A ≠ 0 ∨ B ≠ 0) (c : ℕ) : ∀ᶠ m in atTop, ¬ (p : ℤ_[p]) ^ (2 * m) ∣ A + p ^ (m + c) * B := by
  have p0 : (p : ℤ_[p]) ≠ 0 := NeZero.ne _
  have k : ∀ x : ℤ_[p], x ≠ 0 → ∀ᶠ m in atTop, ¬ (p : ℤ_[p]) ^ m ∣ x := fun x o => (eventually_gt_atTop x.valuation).mono fun m a b =>
    a.not_ge ((PadicInt.mem_span_pow_iff_le_valuation x o m).1 (Ideal.mem_span_singleton.2 b))
  obtain rfl | a := eq_or_ne A 0
  · refine (k (p ^ c * B) (mul_ne_zero (pow_ne_zero _ p0) (by simpa using h))).mono fun m a b => a ?_
    rwa [zero_add, two_mul, pow_add, pow_add, mul_assoc, mul_dvd_mul_iff_left (pow_ne_zero _ p0)] at b
  · exact (k A a).mono fun m a b => a ((dvd_add_left ((pow_dvd_pow _ le_self_add).mul_right B)).1 ((pow_dvd_pow _ (by omega)).trans b))
theorem exists_eq_mul_pow_of_pow_dvd_sub {e l : G →* Multiplicative ℤ_[p]} (a : Continuous e) (b : Continuous l) {k : ℕ} (h : ∀ y, (p : ℤ_[p]) ^ k ∣ toAdd (e y) - toAdd (l y)) :
    ∃ f : G →* Multiplicative ℤ_[p], Continuous f ∧ e = l * f ^ p ^ k := by
  choose f u using h
  have i := mul_right_injective₀ (pow_ne_zero k (NeZero.ne (p : ℤ_[p])))
  refine ⟨.mk' (fun y => ofAdd (f y)) fun y z => congrArg ofAdd (i ?_), continuous_ofAdd.comp (((continuous_const_mul _).isClosedEmbedding i).isInducing.continuous_iff.2 ?_), MonoidHom.ext fun y => toAdd.injective ?_⟩
  · change _ * f _ = _ * (f y + f z)
    rw [mul_add, ← u, ← u, ← u, map_mul e, map_mul l, toAdd_mul, toAdd_mul]; ring
  · exact (funext u : _ = _ ∘ f) ▸ (continuous_toAdd.comp a).sub (continuous_toAdd.comp b)
  · simp [← u]
end
end ProPGrothendieck.CurveTowers.O
