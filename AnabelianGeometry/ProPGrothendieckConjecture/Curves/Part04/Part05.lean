import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.Towers
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.CurveTowers.F
open Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
section
variable {k G : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [TopologicalSpace G] (T : BranchedGaloisCover k G)
theorem fieldAction_smul (d : G) (c : k) (z : T.KK) : T.af d (c • z) = c • T.af d z := by
  rw [Algebra.smul_def, map_mul, (tower_mem_fixedField_iff T ⊤ _).1 (IntermediateField.algebraMap_mem _ c) d trivial, Algebra.smul_def]
theorem exists_ne_zero_resolvent_act_eq_smul [IsTopologicalGroup G] [CompactSpace G] (O : OpenSubgroup G) (ψ : O.toSubgroup →* k) (o : IsOpen (ψ.ker : Set O.toSubgroup)) : ∃ y ≠ 0, ∀ d : O.toSubgroup, T.af d y = ψ d • y := by
  have : CompactSpace O.toSubgroup := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  have : Finite (_ ⧸ ψ.ker) := Subgroup.quotient_finite_of_isOpen _ o
  have := Fintype.ofFinite (_ ⧸ ψ.ker)
  let N := ψ.ker.map O.toSubgroup.subtype
  let E := fx k T.af N
  have h : ∀ s t : O.toSubgroup, (s : _ ⧸ ψ.ker) = t ↔ ∀ x : E, T.af s x = T.af t x := fun s t => by
    rw [QuotientGroup.eq, ← Subgroup.mem_map_iff_mem (f := O.toSubgroup.subtype) Subtype.val_injective]
    have e (x : T.KK) : T.af (s.1⁻¹ * t.1) x = x ↔ T.af s x = T.af t x := by
      rw [map_mul, map_inv]
      exact ((T.af s).symm_apply_eq (x := T.af t x) (y := x)).trans eq_comm
    exact ⟨fun m x => (e x).1 ((tower_mem_fixedField_iff T N _).1 x.2 _ m), fun m => MetabelianQuotients.tw_m T (V := N) (O.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ (ψ.ker.isClosed_of_isOpen o)) fun x => (e x).2 (m x)⟩
  let χ : _ ⧸ ψ.ker → E →* T.KK := fun q => (T.af q.out : T.KK →* T.KK).comp (E.val : E →* T.KK)
  have li := (linearIndependent_monoidHom E T.KK).comp χ fun q q' e => by
    rw [← q.out_eq', ← q'.out_eq']
    exact (h _ _).2 fun x => DFunLike.congr_fun e x
  obtain ⟨x, hx⟩ := Function.ne_iff.1 fun e => (((Group.isUnit _).map ψ).map (algebraMap k T.KK)).ne_zero (Fintype.linearIndependent_iff.1 li (fun q => algebraMap k _ (ψ q.out⁻¹)) e 1)
  rw [Finset.sum_apply] at hx
  refine ⟨_, hx, fun g => ?_⟩
  rw [map_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft (g : _ ⧸ ψ.ker)) _ _ fun q => ?_
  have e : ((g * q.out : O.toSubgroup) : _ ⧸ ψ.ker) = ((g : _ ⧸ ψ.ker) * q).out := by rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq']
  have e' : ψ g * ψ ((g : _ ⧸ ψ.ker) * q).out⁻¹ = ψ q.out⁻¹ := by
    have : ψ _ = 1 := QuotientGroup.eq.1 e.symm
    rw [← one_mul (ψ q.out⁻¹), ← this, ← map_mul ψ _ q.out⁻¹, ← mul_assoc, mul_inv_cancel_right, map_mul, mul_comm]
  change T.af g (algebraMap k _ (ψ q.out⁻¹) * T.af q.out x) = ψ g • (algebraMap k _ (ψ ((g : _ ⧸ ψ.ker) * q).out⁻¹) * T.af ((g : _ ⧸ ψ.ker) * q).out x)
  rw [← (h _ _).1 e, ← Algebra.smul_def, ← Algebra.smul_def, fieldAction_smul, smul_smul, e', Subgroup.coe_mul, map_mul]
  rfl
end
variable {p : ℕ} [Fact p.Prime]
theorem pow_appr_eq_pow_of_toZModPow_eq {M : Type} [Monoid M] {ζ : M} {m a : ℕ} (h : ζ ^ p ^ m = 1) {z : ℤ_[p]} (e : PadicInt.toZModPow m z = a) : ζ ^ z.appr m = ζ ^ a := by
  rw [pow_eq_pow_mod _ h, pow_eq_pow_mod a h, (ZMod.natCast_eq_natCast_iff' _ _ _).1 e]
theorem kummerBound_le {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D L} {s a : F} (h : IsSmoothWithCoordinate (p := p) v D L s) (m : a ∈ L) (n : a ≠ 0) (c : F) : v (c * D a / a) ≤ v (c * D s) := by
  rw [mul_div_assoc, map_mul, map_mul, map_div₀]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀' (v.pos n)).2 (h.2.2.2.2 a m).2) (v.nonneg c)
end ProPGrothendieck.CurveTowers.F
