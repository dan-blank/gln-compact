import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.FaithfulPart

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter Polynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Topology Pointwise
theorem mu_xi (k : Type) [Field k] [CharZero k] [IsAlgClosed k] : ∃ ξ : AddChar RatModInt₂ k, Function.Injective ξ := by
  let e : ℚ → ℂ := fun x => Complex.exp (x * (2 * Real.pi * Complex.I))
  have ea (x y) : e (x + y) = e x * e y := by simp [e, add_mul, Complex.exp_add]
  have e1 (x) : e x = 1 ↔ x ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    simp only [e, Complex.exp_eq_one_iff, AddSubgroup.mem_zmultiples_iff, mul_left_inj' Complex.two_pi_I_ne_zero, zsmul_one]
    exact exists_congr fun n => ⟨fun h => by exact_mod_cast h.symm, fun h => by rw [← h]; simp⟩
  have al (x) : e x ∈ algebraicClosure ℚ ℂ := by
    refine (mem_algebraicClosure_iff).2 (IsAlgebraic.of_pow x.den_pos ?_)
    have : e x ^ x.den = 1 := by
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      exact ⟨x.num, by rw [← mul_assoc]; congr 1; exact_mod_cast Rat.den_mul_eq_num x⟩
    rw [this]; exact isAlgebraic_one
  have : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ ℂ) := algebraicClosure.isAlgebraic ℚ ℂ
  let ι : algebraicClosure ℚ ℂ →ₐ[ℚ] k := IsAlgClosed.lift
  let f : ℚ →+ Additive k :=
    { toFun := fun x => Additive.ofMul (ι ⟨e x, al x⟩)
      map_zero' := by
        have : (⟨e 0, al 0⟩ : algebraicClosure ℚ ℂ) = 1 := Subtype.ext ((e1 0).2 (zero_mem _))
        rw [this, map_one]; rfl
      map_add' := fun x y => by
        have : (⟨e (x + y), al _⟩ : algebraicClosure ℚ ℂ) = ⟨e x, al x⟩ * ⟨e y, al y⟩ := Subtype.ext (ea x y)
        rw [this, map_mul]; rfl }
  have f0 (x) : f x = 0 ↔ x ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    rw [← e1]
    change ι ⟨e x, al x⟩ = 1 ↔ _
    rw [map_eq_one_iff ι ι.injective, Subtype.ext_iff]; rfl
  let F : RatModInt₂ →+ Additive k := QuotientAddGroup.lift _ f fun x h => (f0 x).2 h
  refine ⟨AddChar.toAddMonoidHomEquiv.symm F, ?_⟩
  have : Function.Injective F := (injective_iff_map_eq_zero F).2 fun x => QuotientAddGroup.induction_on x fun x h => (QuotientAddGroup.eq_zero_iff x).2 ((f0 x).1 h)
  exact this
end ProPGrothendieck.CurvesOverTowers
