import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part07
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.SmallAdditiveMap
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ZariskiDensity.HyperellipticTower
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ConstantsProjection
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.FixedFieldCurve
import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part05
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.StableSubspaces
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.UniversalCharacter
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FoxCalculus
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.PadicPowers

noncomputable section
namespace ProPGrothendieck.CurveTowers.M
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C Module
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime]
theorem ci_cst {F : Type} [Field F] [Algebra (Qb p) F] (γ : RingAut F) (b : ∀ c : ℚ_[p], γ (algebraMap (Qb p) F (algebraMap _ _ c)) = algebraMap (Qb p) F (algebraMap _ _ c)) :
    ∃ g : RingAut (Qb p), ∀ c, γ (algebraMap _ F c) = algebraMap _ F (g c) := by
  let _ : Algebra ℚ_[p] F := ((algebraMap (Qb p) F).comp (algebraMap ℚ_[p] _)).toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) F := .of_algebraMap_eq fun _ => rfl
  let g : F ≃ₐ[ℚ_[p]] F := .ofRingEquiv (f := γ) b
  exact ⟨(g.restrictNormal (Qb p)).toRingEquiv, fun c => (g.restrictNormal_commutes (Qb p) c).symm⟩
theorem ci_r0 {O : Type} [Group O] [TopologicalSpace O] [IsTopologicalGroup O] (ψ : O →* ℂ_[p]) (d : O) (n : ψ d ≠ 1) (H : Submodule ℂ_[p] (ψ.ker → ℂ_[p]))
    (hH : ∀ l, l ∈ H ↔ l ∈ AbsoluteGenusZero.PadicComplexHoms p ∅ ∧ ∀ (d : O) x, l (MulAut.conjNormal d x) = ψ d * l x) [Module.Finite ℂ_[p] (IR.TwistedFirstCohomology (ψ.comp (⊤ : Subgroup O).subtype))] :
    finrank ℂ_[p] H ≤ finrank ℂ_[p] (IR.TwistedFirstCohomology (ψ.comp (⊤ : Subgroup O).subtype)) := by
  let ψ' := ψ.comp (⊤ : Subgroup O).subtype
  let k : (⊤ : Subgroup O) → ψ.ker := fun y => ⟨y.1 * d * y.1⁻¹ * d⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, mul_right_comm (ψ _), ← map_mul, mul_assoc, ← map_mul]; simp⟩
  have kc : Continuous k := Continuous.subtype_mk (by fun_prop) _
  let F : H →ₗ[ℂ_[p]] IR.ContinuousTwistedCocycles ψ' := (LinearMap.funLeft _ _ k).restrict fun l m => Submodule.subset_span ⟨((hH l).1 m).1.1.comp kc, fun u v => by
    change l (k _) = l (k u) + ψ u.1 * l (k v)
    rw [← ((hH l).1 m).2, add_comm, ← ((hH l).1 m).1.2.1]
    exact congrArg l (Subtype.ext (by simp [k, mul_assoc]))⟩
  have i : Function.Injective ((Submodule.mkQ ((IR.TwistedCoboundaries ψ').submoduleOf (IR.ContinuousTwistedCocycles ψ'))).comp F) := (injective_iff_map_eq_zero _).2 fun l o => by
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at o
    obtain ⟨a, w⟩ := Submodule.mem_span_singleton.1 (show (F l).1 ∈ IR.TwistedCoboundaries ψ' from o)
    refine Subtype.ext (funext fun y => ?_)
    have w : a * (ψ y.1 - 1) = l.1 (k ⟨y.1, trivial⟩) := congrFun w ⟨y.1, trivial⟩
    have v := ((hH _).1 l.2).1.2.1 (k ⟨y.1, trivial⟩) (MulAut.conjNormal d y)
    rw [← w, show ψ y.1 = 1 from y.2, ((hH _).1 l.2).2, show k ⟨y.1, trivial⟩ * MulAut.conjNormal d y = y from Subtype.ext (by simp [k, mul_assoc])] at v
    exact mul_left_cancel₀ (sub_ne_zero.2 n) (show _ * l.1 y = _ * 0 by linear_combination -v)
  exact LinearMap.finrank_le_finrank_of_injective i
open scoped MvPowerSeries.WithPiTopology in
theorem ci_rk (Y : ClosedProPSurfaceGroup p) (O : OpenSubgroup Y.Q) (ψ : O.toSubgroup →* ℂ_[p]) (c : Continuous ψ) (d : O.toSubgroup) (n : ψ d ≠ 1) (H : Submodule ℂ_[p] (ψ.ker → ℂ_[p]))
    (hH : ∀ l, l ∈ H ↔ l ∈ AbsoluteGenusZero.PadicComplexHoms p ∅ ∧ ∀ (d : O.toSubgroup) x, l (MulAut.conjNormal d x) = ψ d * l x) : finrank ℂ_[p] H ≤ O.toSubgroup.index * (2 * Y.g - 2) := by
  have : CompactSpace O.toSubgroup := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  obtain ⟨h, x, sy⟩ := (systemsCocyclesSecondHomology_holds p Y O.toSubgroup).1 O.isOpen
  have e1 := ((systemsCocyclesSecondHomology_holds p Y O.toSubgroup).2 h x sy).1
  obtain ⟨-, z, -, sf⟩ := sy
  let Z : ClosedProPSurfaceGroup p := { Q := O.toSubgroup, g := h, a := _, b := _, odd := Y.odd, pro := exists_index_eq_prime_pow_of_isOpen Y _ O.isOpen, sf := sf }
  have pr : AbsoluteGrothendieck.SecondMomentDistributions.ProP p Z.Q := fun N o _ => Z.pro ⟨N, o⟩
  have a5 : ∀ k ∈ (MulAut.conj (G := Z.Q)).range, Continuous k ∧ ∀ l m : Z.Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p (k ∘ Z.a) (k ∘ Z.b) l m = om p Z.a Z.b l m := by
    rintro _ ⟨q, rfl⟩
    exact ⟨show Continuous fun y => q * y * q⁻¹ by fun_prop, fun l m _ _ => by simp [om]⟩
  obtain ⟨h', x', χ, uv⟩ := IR.universalStatement_holds p Z.Q _ _ _ _ Y.odd pr Z.sf le_rfl a5 ⊤ isOpen_univ
  have e2 := ((systemsCocyclesSecondHomology_holds p Z ⊤).2 h' _ ⟨isOpen_univ, x', fun _ => rfl, uv.2.1⟩).1
  have cr : MarkedSurfaceGroups.IsOpenCharacteristicSubgroup (⊤ : Subgroup Z.Q) := ⟨isOpen_univ, fun _ _ _ _ => trivial⟩
  obtain ⟨f1, -, f3, -⟩ := IR.foxVectorStatement_holds p Z.Q _ _ _ _ Y.odd pr Z.sf le_rfl a5 ⊤ h' x' χ cr uv
  obtain ⟨⟨J, t, δ, j⟩, r⟩ := IR.foxMatrixStatement_of_foxVector IR.foxVectorStatement_holds p Z.Q _ _ _ _ Y.odd pr Z.sf le_rfl a5 ⊤ h' x' χ cr uv id IR.gi_id
  let ψ' : (⊤ : Subgroup O.toSubgroup) →* ℂ_[p] := ψ.comp (Subgroup.subtype _)
  obtain ⟨ev, c', e⟩ := f3 ((TrivSqZeroExt.inlHom ℂ_[p] ℂ_[p]).toMonoidHom.comp ψ') (TrivSqZeroExt.continuous_inl.comp (c.comp continuous_subtype_val))
  have e' : ∀ y, ψ' y = ((TrivSqZeroExt.fstHom ℂ_[p] ℂ_[p] ℂ_[p]).toRingHom.comp ev) (χ y) := fun y => congrArg TrivSqZeroExt.fst (DFunLike.congr_fun e y).symm
  obtain ⟨β⟩ := (r J t δ j _ ((TrivSqZeroExt.fstHom ℂ_[p] ℂ_[p] ℂ_[p]).toRingHom.comp ev) ψ' (TrivSqZeroExt.continuous_fst.comp c') (MonoidHom.ext e') (by
      by_contra! u
      simp only [isUnit_iff_ne_zero, not_not] at u
      obtain ⟨α, -, w⟩ := f1 ⟨d, trivial⟩
      refine n ((e' ⟨d, trivial⟩).trans ?_)
      rw [sub_eq_iff_eq_add.1 w.symm, map_add, map_sum, map_one]
      simp only [map_mul, u, mul_zero, Finset.sum_const_zero, zero_add])).1
  have := Module.Finite.of_basis β
  refine (ci_r0 ψ d n H hH).trans ?_
  rw [finrank_eq_card_basis β, Fintype.card_fin, e2, Subgroup.index_top, show Z.g = h from rfl, e1, show 2 * Y.g - 2 = 2 * (Y.g - 1) by omega, Nat.mul_left_comm]
  omega
theorem ci_inj {R G H V : Type} [Field R] [AddCommGroup H] [Module R H] [AddCommGroup V] [Module R V] {η : G → End R H} {ρ : G → End R V} (a : Algebra.adjoin R (Set.range η) = ⊤)
    {A : H →ₗ[R] V} (e : ∀ g, A ∘ₗ η g = ρ g ∘ₗ A) (n : A ≠ 0) : Function.Injective A := (injective_iff_map_eq_zero _).2 fun l o => by_contra fun m => n (LinearMap.ext fun l' => by
  have k : ∀ t ∈ Algebra.adjoin R (Set.range η), ∀ l, A l = 0 → A (t l) = 0 := fun t i => by
    induction i using Algebra.adjoin_induction with
    | mem t i => obtain ⟨g, rfl⟩ := i; exact fun l o => (LinearMap.congr_fun (e g) l).trans (by simp [o])
    | algebraMap r => exact fun l o => by simp [o]
    | add s t _ _ a b => exact fun l o => by simp [a l o, b l o]
    | mul s t _ _ a b => exact fun l o => a _ (b l o)
  obtain ⟨f, w⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff R l).1 m)
  simpa [w] using k (f.smulRight l') (a ▸ trivial) l o)
theorem ci_span {R H V : Type} [Field R] [AddCommGroup H] [Module R H] [AddCommGroup V] [Module R V] {η : End R H} {ρ : End R V} {B : Set (H →ₗ[R] V)} (e : ∀ T ∈ B, T ∘ₗ η = ρ ∘ₗ T)
    {A} (m : A ∈ Submodule.span R B) : A ∘ₗ η = ρ ∘ₗ A :=
  Submodule.span_induction e (by simp) (fun _ _ _ _ a b => by rw [LinearMap.add_comp, LinearMap.comp_add, a, b]) (fun _ _ _ a => by rw [LinearMap.smul_comp, LinearMap.comp_smul, a]) m
end ProPGrothendieck.CurveTowers.M
