import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.HyperbolicMarkedExtension
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.MovingCuspExistence
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FrobeniusGroupData

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter
section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
theorem mem_fixingSubgroup_isOfFinOrder_iff (s : Ω ≃ₐ[K] Ω) : s ∈ fixingSubgroup _ {y : Ω | IsOfFinOrder y} ↔ ∀ y, IsOfFinOrder y → s y = y := mem_fixingSubgroup_iff _
theorem isOfFinOrder_algEquiv_apply (s : Ω ≃ₐ[K] Ω) {y : Ω} (h : IsOfFinOrder y) : IsOfFinOrder (s y) := MonoidHom.isOfFinOrder (s : Ω →* Ω) h
theorem exists_algEquiv_apply_eq_pow_of_isOfFinOrder (s : Ω ≃ₐ[K] Ω) {y : Ω} (h : IsOfFinOrder y) : ∃ a : ℕ, s y = y ^ a := by
  have : NeZero (orderOf y) := ⟨h.orderOf_pos.ne'⟩
  obtain ⟨a, -, e⟩ := (IsPrimitiveRoot.orderOf y).eq_pow_of_pow_eq_one (ξ := s y) (by rw [← map_pow, pow_orderOf_eq_one, map_one])
  exact ⟨a, e.symm⟩
theorem div_mem_fixingSubgroup_isOfFinOrder {s t : Ω ≃ₐ[K] Ω} (h : ∀ y, IsOfFinOrder y → s y = t y) : s / t ∈ fixingSubgroup _ {y : Ω | IsOfFinOrder y} := (mem_fixingSubgroup_isOfFinOrder_iff _).2 fun y a => by
  rw [div_eq_mul_inv, AlgEquiv.mul_apply, h _ (isOfFinOrder_algEquiv_apply _ a), ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
theorem commutator_mem_fixingSubgroup_isOfFinOrder (s t : Ω ≃ₐ[K] Ω) : s * t * s⁻¹ * t⁻¹ ∈ fixingSubgroup _ {y : Ω | IsOfFinOrder y} := by
  rw [show s * t * s⁻¹ * t⁻¹ = s * t / (t * s) by rw [div_eq_mul_inv]; group]
  refine div_mem_fixingSubgroup_isOfFinOrder fun y h => ?_
  obtain ⟨a, e⟩ := exists_algEquiv_apply_eq_pow_of_isOfFinOrder s h
  obtain ⟨b, d⟩ := exists_algEquiv_apply_eq_pow_of_isOfFinOrder t h
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, d, map_pow, e, map_pow, d, pow_right_comm]
theorem isClosed_fixingSubgroup_isOfFinOrder [Algebra.IsAlgebraic K Ω] : IsClosed (fixingSubgroup (Ω ≃ₐ[K] Ω) {y : Ω | IsOfFinOrder y} : Set (Ω ≃ₐ[K] Ω)) := by
  convert isClosed_biInter (s := {y : Ω | IsOfFinOrder y}) fun y _ => Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral (K := K) y) using 1
  exact Set.ext fun s => (mem_fixingSubgroup_isOfFinOrder_iff s).trans (by simp [AlgEquiv.smul_def])
theorem cy_eq_of_map_isOfFinOrder_eq_pow (p : ℕ) [Fact p.Prime] [IsAlgClosed Ω] (hp : (p : Ω) ≠ 0) (s : Ω ≃ₐ[K] Ω) (q : ℕ) (h : ∀ y, IsOfFinOrder y → s y = y ^ q) : (cy p K Ω s : ℤ_[p]) = q := by
  have : NeZero (p : Ω) := ⟨hp⟩
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  have n0 : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have : NeZero (p ^ n) := ⟨n0.ne'⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (p ^ n)
  refine ZMod.val_injective _ (hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ((cyclotomicCharacter.spec p (MulSemiringAction.toRingAut (Ω ≃ₐ[K] Ω) Ω s) z hz.pow_eq_one).symm.trans ?_))
  rw [map_natCast, ZMod.val_natCast, ← pow_eq_pow_mod _ hz.pow_eq_one]
  exact h z (isOfFinOrder_iff_pow_eq_one.2 ⟨_, n0, hz.pow_eq_one⟩)
end
end ProPGrothendieck.MarkedExtensions₂.B
