import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.DeterminantStatements

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Module Function LinearMap
open Polynomial (cyclotomic_prime_pow_eq_geom_sum aeval_X)
variable {p : ℕ} [Fact p.Prime] {G A E X U W : Type} [Group G] [Group A] [AddCommGroup E] [Module ℚ_[p] E] [AddCommGroup X] [Module ℚ_[p] X] [AddCommGroup U] [Module ℚ_[p] U] [AddCommGroup W] [Module ℚ_[p] W]
def Cy.pb (C : Cy p A E) (π : G →* A) (H : Subgroup G) (h : ∀ σ ∈ C.H, ∃ γ ∈ H, π γ = σ) : Cy p G E where
  H := H
  I := C.I.comap π
  t := C.t ∘ π
  q := C.q
  anticommutingUnits := ⟨fun i => ⟨(C.anticommutingUnits.1 i).1, fun σ m => (C.anticommutingUnits.1 i).2 _ m⟩, C.anticommutingUnits.2⟩
  mul := ⟨by simp [C.mul.1], fun σ m σ' m' => by simp [C.mul.2 _ m _ m']⟩
  rb M _ _ _ g n j a := by
    choose! f f1 f2 using h
    exact C.rb M (g ∘ f) n j fun σ m => ⟨(a _ (f1 σ m)).1, fun i => ((a _ (f1 σ m)).2 i).trans (by rw [Function.comp_apply, f2 σ m])⟩
theorem lq_inj {z : End ℚ_[p] X} (h : z ^ p = 1) {v : X} (m : v ∈ (z - 1).range) (e : z v = v) : v = 0 := by
  have a : (∑ i ∈ Finset.range p, z ^ i) v = (p : ℚ_[p]) • v := by
    simp [LinearMap.sum_apply, fun i => (End.pow_apply z i v).trans (iterate_fixed e i), Nat.cast_smul_eq_nsmul]
  obtain ⟨x, rfl⟩ := m
  rw [← End.mul_apply, geom_sum_mul, h, sub_self] at a
  exact (smul_eq_zero.1 a.symm).resolve_left (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
end ProPGrothendieck.AbsoluteGenusZero.N
