import AnabelianGeometry.ProPGrothendieckConjecture.BigImage.BigImageDefs
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.CommutatorTraces
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.ProfiniteGroups
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.BigImage.DiscFrameStatements
import AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ConstantsProjection

noncomputable section
namespace ProPGrothendieck.BigImage₂
open Filter Topology Function Multiplicative ProPGrothendieck.MonodromyTensorLemmas ProPGrothendieck.MonodromyTensorLemmas.M
variable {p : ℕ} [hp : Fact p.Prime] {Q E G : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] [Group G] [TopologicalSpace G] {k : E →* MulAut Q}
theorem continuous_padicInt_toZMod₅ : Continuous (PadicInt.toZMod : ℤ_[p] → ZMod p) := continuous_of_continuousAt_zero PadicInt.toZMod.toAddMonoidHom (tendsto_nhds_of_eventually_eq (mem_of_superset (Metric.ball_mem_nhds 0 one_pos) fun z m =>
  (PadicInt.ker_toZMod.ge (PadicInt.mem_nonunits.2 (mem_ball_zero_iff.1 m))).trans (map_zero _).symm))
theorem exists_surface_generators_of_openSubgroup (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (O : OpenSubgroup Y.Q) : ∃ a b : Fin (O.toSubgroup.index * (Y.g - 1) + 1) → O.toSubgroup, IsProPSurfaceGroup p a b := by
  obtain ⟨s1, s2⟩ := SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds p Y O.toSubgroup
  obtain ⟨n, x, sy⟩ := s1 O.isOpen
  rw [← (s2 n x sy).1]
  obtain ⟨-, z, -, sf⟩ := sy
  exact ⟨_, _, sf⟩
theorem exists_root_of_inner_on_proper_layer {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {V : OpenSubgroup Y.Q} [V.toSubgroup.Normal] (n : V.toSubgroup.index ≠ 1) : ∃ (a : Y.Q) (m : a ^ p ∈ V) (l : V.toSubgroup →* Multiplicative ℤ_[p]), Continuous l ∧ (∀ z, l (MulAut.conjNormal a z) = l z) ∧ ¬ (p : ℤ_[p]) ∣ (l ⟨_, m⟩).toAdd := by
  have := V.toSubgroup.quotient_finite_of_isOpen V.isOpen
  obtain ⟨e, i⟩ := Y.pro V
  obtain ⟨c, o⟩ := exists_prime_orderOf_dvd_card' (G := Y.Q ⧸ V.toSubgroup) p (i.symm.subst (motive := (p ∣ ·)) (dvd_pow_self p fun z => n (by simp [i, z])))
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ c
  let A := Subgroup.zpowers (QuotientGroup.mk' V.toSubgroup a)
  have le : V.toSubgroup ≤ A.comap (QuotientGroup.mk' _) := fun y m => show _ ∈ A from ((QuotientGroup.eq_one_iff y).2 m).symm.subst (motive := (· ∈ A)) A.one_mem
  let U : OpenSubgroup Y.Q := ⟨_, Subgroup.isOpen_mono le V.isOpen⟩
  obtain ⟨x, y, s⟩ := exists_surface_generators_of_openSubgroup Y U
  let ε : A ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq (p := p) ((Nat.card_zpowers _).trans o) (by simp)
  let χ : U.toSubgroup →* Multiplicative (ZMod p) := ε.toMonoidHom.comp ((QuotientGroup.mk' _).subgroupComap A)
  have k z : χ z = 1 ↔ z.1 ∈ V := (ε.map_eq_one_iff (x := ⟨_, z.2⟩)).trans (Subtype.ext_iff.trans (QuotientGroup.eq_one_iff z.1))
  obtain ⟨L, cL, l1, l2⟩ := FinitelyGeneratedFields.et_ex s (fun i => (χ (x i)).toAdd.val) fun i => (χ (y i)).toAdd.val
  have := QuotientGroup.discreteTopology V.isOpen
  have q : (PadicInt.toZMod (p := p)).toAddMonoidHom.toMultiplicative.comp L = χ := (s.2.2 _ (IsPGroup.of_card (n := 1) (by simp)) (χ ∘ x) (χ ∘ y) (by simp [rel])).unique
    ⟨(IsLocallyConstant.iff_continuous _).2 (continuous_padicInt_toZMod₅.comp cL), funext fun i => toAdd.injective (by simp [l1]), funext fun i => toAdd.injective (by simp [l2])⟩
    ⟨(IsLocallyConstant.of_discrete ε).comp_continuous ((QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _), rfl, rfl⟩
  replace k z : (p : ℤ_[p]) ∣ (L z).toAdd ↔ z.1 ∈ V := by rw [← k, ← q, ← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]; rfl
  have p0 : (p : ℤ_[p]) ≠ 0 := NeZero.ne _
  choose l hl using fun z : V.toSubgroup => (k ⟨z, le z.2⟩).2 z.2
  let a' : U.toSubgroup := ⟨a, Subgroup.mem_zpowers _⟩
  refine ⟨a, (k (a' ^ p)).1 (by simp), .mk' (ofAdd <| l ·) fun u v => toAdd.injective <| mul_left_cancel₀ p0 ((hl _).symm.trans ((congrArg toAdd (map_mul L ⟨u, le u.2⟩ ⟨v, le v.2⟩)).trans ((congrArg₂ (· + ·) (hl u) (hl v)).trans (mul_add ..).symm))),
    ((continuous_const_mul (p : ℤ_[p])).isClosedEmbedding (mul_right_injective₀ p0)).isInducing.continuous_iff.2 ((cL.comp (continuous_inclusion le)).congr hl), fun z => toAdd.injective <| mul_left_cancel₀ p0 ((hl _).symm.trans (.trans
      (show (L (a' * ⟨z, le z.2⟩ * a'⁻¹)).toAdd = _ by simp) (hl z))), fun d => hp.out.ne_one (o.symm.trans (orderOf_eq_one_iff.2 ((QuotientGroup.eq_one_iff a).2 ((k a').1 (d.trans (mul_left_cancel₀ p0 ((hl _).symm.trans
        (show (L (a' ^ p)).toAdd = _ by simp))).dvd)))))⟩
omit hp
end ProPGrothendieck.BigImage₂
