import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.OrthogonalPairStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.PadicPowers
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ClassStabiliser
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.Main

noncomputable section
namespace ProPGrothendieck.SO.U
open AbsoluteGrothendieck.ProcyclicUniformWeights ProPGrothendieck.SurfaceActionWeightCriterion Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
theorem conj_mem_cyclicClosure_conj {x c : Y.Q} (h : x ∈ Cyc c) (t) : t * x * t⁻¹ ∈ Cyc (t * c * t⁻¹) :=
  Subgroup.topologicalClosure_minimal _ (t := (Cyc _).comap (MulAut.conj t).toMonoidHom) (Subgroup.zpowers_le.2 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)))
    ((Subgroup.isClosed_topologicalClosure _).preimage (show Continuous fun y => t * y * t⁻¹ by fun_prop)) h
theorem form_pow_eq_mul {O : Subgroup Y.Q} {l : Y.Q → ℤ_[p]} (h : IsZeroExtendedHom O l) {y} (w : y ∈ O) (r : ℕ) : l (y ^ r) = r * l y := by
  induction r with
  | zero => simpa using h.2.2 1 O.one_mem 1 O.one_mem
  | succ r i => rw [pow_succ, h.2.2 _ (pow_mem w r) _ w, i]; push_cast; ring
theorem kf_l {O : Subgroup Y.Q} {N : ℕ} (n : ∀ y, y ^ N ∈ O) {l : Y.Q → ℤ_[p]} (h : IsZeroExtendedHom O l) {a y c} (u : a ∈ Cyc c) (v : y ∈ Cyc c) (o : a ≠ 1) (z : l (a ^ N) = 0) : l (y ^ N) = 0 := by
  obtain ⟨e, ce, -, r, -⟩ := (AbsoluteGrothendieck.NodalSurfaceGroup.malnormal_main p Y.Q Y.g _ _ (C.proP_surfaceGroup Y) (isProPSurfaceGroup_surfaceSystem_top Y.sf)).2.2.1 c
  obtain ⟨α, rfl⟩ := r.ge u
  obtain ⟨s, rfl⟩ := r.ge v
  have : ∀ s : ℤ_[p], l (e (ofAdd s) ^ N) = s * l (e (ofAdd 1) ^ N) := congrFun (PadicInt.denseRange_natCast.equalizer (h.1.comp ((ce.comp continuous_ofAdd).pow N)) (by fun_prop) (funext fun k => by
    change l (e (ofAdd (k : ℤ_[p])) ^ N) = k * _
    rw [← form_pow_eq_mul h (n _), pow_right_comm, ← map_pow e _ k, ← ofAdd_nsmul, nsmul_one]))
  exact (this s.toAdd).trans (by rw [(mul_eq_zero.1 ((this α.toAdd).symm.trans z)).resolve_left fun b => o ((congrArg e b).trans (map_one e)), mul_zero])
section
variable {I} (hI : IsIntersectionPairingFamily (Y := Y) I)
include hI
theorem kf_z {W : Subgroup Y.Q} (o : IsOpen (W : Set Y.Q)) {α β c c' t t' y y'} (og : Og β α) (a2 : α ≠ 1) (a3 : α ∈ Cyc c) (b2 : β ≠ 1) (b3 : β ∈ Cyc c') (u : y ∈ Cyc (t * c * t⁻¹) ⊓ W) (u' : y' ∈ Cyc (t' * c' * t'⁻¹) ⊓ W) : I W y' y = 0 := by
  obtain ⟨-, h2, -, h4, -⟩ := hI W o
  have k := u_ho hI o u'.2
  obtain ⟨O, cr, le⟩ := C.exists_Cr_subset_of_isOpen Y o W.one_mem
  have := C.normal_of_Cr cr
  have := O.quotient_finite_of_isOpen cr.1
  have n0 : (O.index : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 O.index_ne_zero_of_finite
  have n := O.pow_index_mem
  refine mul_left_cancel₀ n0 (mul_left_cancel₀ n0 ?_)
  rw [← form_pow_eq_mul k u.2, h2, mul_neg, ← form_pow_eq_mul (u_ho hI o (pow_mem u.2 _)) u'.2, (h4 O le cr.1 _ (n y)).2.2 _ fun q _ => Subgroup.Normal.conj_mem' inferInstance _ (n y') q, mul_zero, mul_zero, neg_eq_zero]
  refine finsum_eq_zero_of_forall_eq_zero fun q => ?_
  generalize q.out.1 = q
  have := kf_l n (u_ho hI cr.1 (n y)) (conj_mem_cyclicClosure_conj (conj_mem_cyclicClosure_conj b3 t') q⁻¹) (conj_mem_cyclicClosure_conj u'.1 q⁻¹) (fun e => b2 (conj_eq_one_iff.1 (conj_eq_one_iff.1 e))) (by
    rw [(hI O cr.1).2.1, kf_l n (u_ho hI cr.1 (n _)) (conj_mem_cyclicClosure_conj a3 t) u.1 (by simpa using a2), neg_zero]
    have := (hI O cr.1).2.2.1 (MulAut.conj (q⁻¹ * t')) 1 ⟨(continuous_const.mul continuous_id).mul continuous_const, fun l m _ _ => by simp [om]⟩ (C.Ke_of_Cr cr ((continuous_const.mul continuous_id).mul continuous_const))
      (β ^ O.index) ((q⁻¹ * t')⁻¹ * t * α ^ O.index * ((q⁻¹ * t')⁻¹ * t)⁻¹)
    rw [(pairing_zero_iff hI cr.1).1 (og O cr _ _), mul_zero] at this
    simp only [conj_pow]
    simpa [mul_assoc] using this)
  rwa [conj_pow, inv_inv] at this
end
end ProPGrothendieck.SO.U
