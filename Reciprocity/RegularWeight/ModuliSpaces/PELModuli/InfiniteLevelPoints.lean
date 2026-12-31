import Reciprocity.RegularWeight.ModuliSpaces.Correspondences.Statement
import Functoriality.SmallRank.ModuliSpaces.IntegralModels.LiftExistence
import Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
import Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.DiscreteValuationCompletion
import Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.ReductionSystems
import Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.EndomorphismBaseChange
import Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ModuliScheme
import Functoriality.SmallRank.ModuliSpaces.PELModuli.NoetherianSpectrum
import Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Reciprocity.RegularWeight.ModuliSpaces.Correspondences.AmbientScheme
import Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.FrobeniusSymmetricTensors
import Functoriality.SmallRank.ModuliSpaces.UnitaryCorrespondences.SpecialFibre
import Reciprocity.RegularWeight.ModuliSpaces.ExtremeCell.OrdinaryLocus
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
set_option linter.style.haveILetI false
noncomputable section
namespace IwahoriModel.ModuliPoints.InfiniteLevelPointLifts
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
open _root_.IwahoriModel _root_.IwahoriModel.IsogenyCorrespondence _root_.IwahoriModel.SG
variable (c : Cy)

theorem s_inj : Function.Injective c.sΩ := c.𝒪.subtype_injective.comp c.rinj

theorem isUnit_discriminant_generic : IsUnit ((c.sΩ.comp c.s₀) c.D.dis) := c.ok.2.2.map c.sΩ

theorem lift_f (y : c.A.Lifts) : (y.1 ≫ c.a) ≫ c.S.f = spm c.r := by
  rw [Category.assoc, c.sq.w, ← Category.assoc, y.2, Category.id_comp]

theorem lift_ex {y : Sp c.𝒪 ⟶ c.S.X} (h : y ≫ c.S.f = spm c.r) : ∃ L : c.A.Lifts, L.1 ≫ c.a = y :=
  ⟨⟨c.sq.lift y (𝟙 _) (by rw [h, Category.id_comp]), c.sq.lift_snd _ _ _⟩, c.sq.lift_fst _ _ _⟩

theorem red_i (y : c.A.Lifts) : y.red.1 ≫ c.A.i = spm (residue c.𝒪) ≫ y.1 := c.A.sqs.lift_fst _ _ _

theorem pts_f (x : c.A.Pts) : x.1 ≫ c.A.i ≫ c.A.f = spm (residue c.𝒪) := by
  rw [c.A.sqs.w, ← Category.assoc, x.2, Category.id_comp]

theorem specMap_residueField_eq_comp : spm c.sκ = spm (residue c.𝒪) ≫ spm c.r := _root_.UnitaryShimuraModels.Cl.specMap_comp_eq₁₃ _ _

theorem pts_s (x : c.A.Pts) : (x.1 ≫ c.ia) ≫ c.S.f = spm c.sκ := by
  rw [specMap_residueField_eq_comp, ← pts_f c x]
  simp only [Cy.ia, Category.assoc, c.sq.w]

theorem pts_ext {x x' : c.A.Pts} (h : x.1 ≫ c.ia = x'.1 ≫ c.ia) : x = x' := by
  have w : x.1 ≫ c.A.i = x'.1 ≫ c.A.i := c.sq.hom_ext (by simpa only [Category.assoc, Cy.ia] using h)
    (by simpa only [Category.assoc] using (pts_f c x).trans (pts_f c x').symm)
  exact Subtype.ext (c.A.sqs.hom_ext w (x.2.trans x'.2.symm))

theorem lift_reduction_comp_inclusion (y : c.A.Lifts) : y.red.1 ≫ c.ia = spm (residue c.𝒪) ≫ y.1 ≫ c.a := by
  rw [Cy.ia, ← Category.assoc, red_i, Category.assoc]

theorem red_eq {y : c.A.Lifts} {x : c.A.Pts} (h : spm (residue c.𝒪) ≫ y.1 ≫ c.a = x.1 ≫ c.ia) : y.red = x :=
  pts_ext c ((lift_reduction_comp_inclusion c y).trans h)

theorem pts_lift (x : c.A.Pts) : ∃ y : c.A.Lifts, y.red = x := by
  haveI := c.S.flat
  haveI : Smooth c.S.f := SmoothOfRelativeDimension.smooth c.dm c.S.f
  let σ : c.O₀ →+* c.Ω := c.sΩ
  letI : Algebra c.O₀ c.Ω := σ.toAlgebra
  haveI : FaithfulSMul c.O₀ c.Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 (s_inj c)
  haveI : Algebra.IsAlgebraic c.O₀ c.Ω := by
    refine ⟨fun z => ?_⟩
    obtain ⟨P, hP0, hP⟩ := c.alg z
    obtain ⟨Q, hQ⟩ := Polynomial.map_surjective σ.rangeRestrict σ.rangeRestrict_surjective P
    refine ⟨Q, fun h0 => hP0 (by rw [← hQ, h0, Polynomial.map_zero]), ?_⟩
    rw [← hQ, Polynomial.aeval_def, Polynomial.eval₂_map] at hP
    exact hP
  obtain ⟨g, hg, hg'⟩ := _root_.UnitaryShimuraModels.SpecialisationLifting.exists_specializes_generic_of_flat c.O₀ c.S.X c.S.f ((x.1 ≫ c.ia).base (closedPoint _))
  obtain ⟨y, hy, hy'⟩ := _root_.UnitaryShimuraModels.specL_holds c.O₀ c.Ω c.𝒪 c.r rfl c.S.X c.S.f (x.1 ≫ c.ia) (pts_s c x) ⟨g, hg, hg'⟩
  obtain ⟨L, hL⟩ := lift_ex c hy
  exact ⟨L, red_eq c (by rw [hL, hy'])⟩
theorem lift_p (oa : ObjAt) (lc : LevelStructureCalculus) (y : c.A.Lifts) :
    ∃ q : InfiniteLevelPoint c.D (c.sΩ.comp c.s₀), c.toCx.IsPointOfTowerPoint c.sΩ q (spm c.𝒪.subtype ≫ y.1 ≫ c.a) := by
  have hf : (spm c.𝒪.subtype ≫ y.1 ≫ c.a) ≫ c.S.f = spm c.sΩ := by
    rw [Category.assoc, lift_f, ← _root_.UnitaryShimuraModels.Cl.specMap_comp_eq₁₃]
  obtain ⟨u, hu⟩ := (oa c.toCx).1 c.Ω c.sΩ _ hf
  have ad := (c.S.adm c.sΩ u (s_inj c)).1 ⟨_, hu⟩
  obtain ⟨q, hq⟩ := ((lc c.k c.D c.Ω (c.sΩ.comp c.s₀) c.i (isUnit_discriminant_generic c)).1 u).1 ad
  exact ⟨q, u, hq, hu⟩

end IwahoriModel.ModuliPoints.InfiniteLevelPointLifts
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace IwahoriModel.ModuliPoints.InfiniteLevelPointLifts
open _root_.MiddleDegreeVanishing (GenericallyEtaleCorrespondence)
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
open _root_.MiddleDegreeVanishing (GenericallyEtaleCorrespondence)
open _root_.IwahoriModel _root_.IwahoriModel.IsogenyCorrespondence _root_.IwahoriModel.SG
variable {c : Cy} {w : c.D.I} {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E} {lw : PELLocalDataAtPlace c.D c.L w v}

theorem heckeSet_nonempty (j : ℕ) : (UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j).Nonempty := by
  obtain ⟨ϖ, h⟩ := UnitarySimilitudeShimura.CC.ex_unif v
  have h1 : (1 : LocalGL₃ v) ∈ UnitarySimilitudeShimura.IntegralGLSet v (2 * Rank.r) := by
    have : UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ (1 : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E v)) := fun a b => by
      rw [Matrix.one_apply]; split_ifs <;> simp
    exact ⟨by simpa using this, by simpa using this⟩
  exact ⟨UnitarySimilitudeShimura.LocalHeckeLift.dj j (Units.mk0 ϖ (UnitarySimilitudeShimura.CC.unif_ne h)), 1, h1, 1, h1, ϖ, h, by simp [UnitarySimilitudeShimura.LocalHeckeLift.partialDiagonal_val]⟩

end IwahoriModel.ModuliPoints.InfiniteLevelPointLifts
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace IwahoriModel.AdelicLattices.LieEigenspaceSpecialisation
open _root_.IwahoriModel _root_.IwahoriModel.SG
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints KEq Nrm Ros)
open _root_.UnitaryShimuraModels.AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k}

theorem isPol_polarisedObject {t : ℕ} {T : Type} [CommRing T] (x : PObj D t T) : IsPol x.ob x.cl t where
  ros b S s p q := by
    have h := (_root_.UnitaryShimuraModels.Md.rosati_iff_isRosatiFamily x.i x.inv).1 x.ros (star b) S s p q
    rw [star_star] at h
    exact h.symm
  ker T' _ _ p h := (x.ker T' p).1 ((_root_.UnitaryShimuraModels.Cl.inK_iff_pairing_eq_zero x.inv p).2 fun T'' ψ y => by
    rw [_root_.UnitaryShimuraModels.Cl.bil_comm]; exact h T'' ψ y)

theorem mult_iff {t : ℕ} {T : Type} [CommRing T] (x y : PObj D t T) (φ : Hom x.X y.X) (m : ℕ) :
    Mult x.cl y.cl φ m ↔ SameCl x.X (pb (Hom.m φ) y.L) (tp x.L m) := by
  rw [_root_.UnitaryShimuraModels.Cl.sameCl_iff (_root_.UnitaryShimuraModels.Cl.invertible_pullback _ y.inv) (_root_.UnitaryShimuraModels.Cl.invertible_tensorPower x.inv m)]
  refine forall_congr' fun S => forall_congr' fun s => forall_congr' fun p => forall_congr' fun q => ?_
  rw [_root_.UnitaryShimuraModels.Cl.cl_pullback₂ _ y.inv, _root_.UnitaryShimuraModels.Cl.bil_picPullback_eq_bil_app, _root_.UnitaryShimuraModels.Cl.cl_tensorPower x.inv, _root_.UnitaryShimuraModels.Cl.bil_nsmul]

theorem lineBundleIso_pullback_of_multiplier_one₂ {t : ℕ} {T : Type} [CommRing T] [IsNoetherianRing T] (x y : PObj D t T) (θ : Hom x.X y.X)
    (hl : IsOrderLinearHom x.i y.i θ) (hm : Mult x.cl y.cl θ 1) : LocallyIsomorphicOnBase x.X (pb (Hom.m θ) y.L) x.L := by
  have hs : SameCl x.X (pb (Hom.m θ) y.L) x.L := by
    rw [_root_.UnitaryShimuraModels.Cl.sameCl_iff (_root_.UnitaryShimuraModels.Cl.invertible_pullback _ y.inv) x.inv]
    intro S s p q
    rw [_root_.UnitaryShimuraModels.Cl.cl_pullback₂ _ y.inv, _root_.UnitaryShimuraModels.Cl.bil_picPullback_eq_bil_app]
    exact (hm S s p q).trans (one_smul _ _)
  exact ((_root_.UnitaryShimuraModels.Done.rosCalc T D.g x.X D.O x.i).2.2.2.2 (D.a : D.O) D.t₀ D.a.2 D.odd D.a_tr).1 _ _
    (_root_.UnitaryShimuraModels.Cl.invertible_pullback _ y.inv) x.inv hs (_root_.UnitaryShimuraModels.Hf.nrm_hom θ hl _ y.inv y.nrm) x.nrm

section lin
variable (L : SplitPlaceIdempotents D.O D.I) {κ : Type} [Field κ] (s : 𝓞 k →+* κ) {V : Type} [AddCommGroup V] [Module κ V]
  (E : D.O →+* Module.End κ V)

theorem E_int (n : ℤ) (v : V) : E (n : D.O) v = (n : κ) • v := by
  rw [map_intCast, Module.End.intCast_apply, Int.cast_smul_eq_zsmul]

theorem E_nat (n : ℕ) (v : V) : E (n : D.O) v = (n : κ) • v := by
  rw [map_natCast, Module.End.natCast_apply, Nat.cast_smul_eq_nsmul]

theorem l_zero (h : OvL L s) : (L.l : κ) = 0 := by
  simpa [maximalIdeal_eq_bot] using h.1

theorem s_e (h : OvL L s) (j : D.I) : s (D.τ j (L.e j)) = 1 := by
  have := h.2.2 j j
  simpa [maximalIdeal_eq_bot, sub_eq_zero] using this

theorem eig_e (h : OvL L s) (j : D.I) (v : V) :
    E D.α (E (L.e j) v) = s (D.τ j D.α) • E (L.e j) v := by
  obtain ⟨n, b, hb⟩ := L.split j D.α
  have hl := l_zero L s h
  have h1 : s (D.τ j D.α) = (n : κ) := by
    have := congrArg (fun z => s (D.τ j z)) hb
    simpa [s_e L s h j, hl] using this
  have h2 := congrArg (fun z => E z v) hb
  simp only [map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply] at h2
  rw [h1, h2, E_int (κ := κ), E_nat (κ := κ), hl, zero_smul, add_zero]

theorem e_sum (h : OvL L s) (v : V) : ∑ j, E (L.e j) v = v := by
  obtain ⟨b, hb⟩ := L.e_sum
  have h2 := congrArg (fun z => E z v) hb
  simp only [map_sum, map_add, map_mul, map_one, LinearMap.add_apply, LinearMap.sum_apply,
    Module.End.mul_apply, Module.End.one_apply] at h2
  rw [h2, E_nat (κ := κ), l_zero L s h, zero_smul, add_zero]

theorem sep_s (h : IsUnit (s D.dis)) : Function.Injective fun j => s (D.τ j D.α) := by
  intro j j' e
  by_contra hne
  apply h.ne_zero
  rw [Dat.dis, map_mul, map_prod]
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hne, Finset.mem_univ j'⟩) ?_
  rw [map_sub, sub_eq_zero]
  exact e

theorem eig (h : OvL L s) (hd : Function.Injective fun j => s (D.τ j D.α)) (j : D.I) (v : V) :
    E (L.e j) v = v ↔ E D.α v = s (D.τ j D.α) • v := by
  constructor
  · intro hv
    have := eig_e L s E h j v
    rwa [hv] at this
  · intro hv
    have off : ∀ j', j' ≠ j → E (L.e j') v = 0 := fun j' hj => by
      have h1 := eig_e L s E h j' v
      have h2 : E D.α (E (L.e j') v) = E (L.e j') (E D.α v) := by
        rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]
      rw [h2, hv, map_smul] at h1
      have h3 : (s (D.τ j D.α) - s (D.τ j' D.α)) • E (L.e j') v = 0 := by
        rw [sub_smul, h1, sub_self]
      exact (smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 fun e => hj (hd e.symm))
    have := e_sum L s E h v
    rwa [Finset.sum_eq_single j (fun j' _ hj => off j' hj) (fun hj => (hj (Finset.mem_univ j)).elim)] at this
end lin

theorem lieAlgebraPart_eq_eigenspace (K : IwahoriModel.LocalIsogenyCalculus) (L : SplitPlaceIdempotents D.O D.I) {κ : Type} [Field κ] [IsAlgClosed κ] (s : 𝓞 k →+* κ)
    (h : OvL L s) (hd : Function.Injective fun j => s (D.τ j D.α)) (X : AbelianSchemeWithAction D.O κ D.g) (j : D.I) (d : X.X.Lie)
    (Dα : Module.End κ d.V) (hα : Lie.IsDifferentialOf d d (End.h (X.i D.α)) Dα) :
    L.LieAlgebraPart j X d = LinearMap.ker (Dα - s (D.τ j D.α) • (1 : Module.End κ d.V)) := by
  let E : D.O →+* Module.End κ d.V := (_root_.UnitaryShimuraModels.Adm.LieDifferentialRingHom d _root_.UnitaryShimuraModels.lieD_holds).comp X.i
  have hE : ∀ b, Lie.IsDifferentialOf d d (End.h (X.i b)) (E b) := fun b => _root_.UnitaryShimuraModels.Adm.isD_Dv d _root_.UnitaryShimuraModels.lieD_holds _
  have hl := l_zero L s h
  obtain ⟨X', ⟨τ⟩⟩ := (K.tw D.O D.I L D.g κ hl).1 1 X
  have hz := ((K.dz D.O D.I L D.g κ hl j X X' τ d).2.2 E hE).2
  have e : Dα = E D.α := _root_.UnitaryShimuraModels.Adm.eq_Dv_of_isD d _root_.UnitaryShimuraModels.lieD_holds _ _ hα
  ext v
  rw [hz, LinearMap.mem_ker, eig L s E h hd, e]
  simp [sub_eq_zero]

end IwahoriModel.AdelicLattices.LieEigenspaceSpecialisation

theorem IwahoriModel.SG.polarisation_of_height_rank (K : IwahoriModel.LocalIsogenyCalculus) (hH : IwahoriModel.Height) (hR : IwahoriModel.RkCalc) : IwahoriModel.SG.PolOf := by
  intro k _ _ D t T _ _
  refine ⟨IwahoriModel.AdelicLattices.LieEigenspaceSpecialisation.isPol_polarisedObject, IwahoriModel.AdelicLattices.LieEigenspaceSpecialisation.mult_iff, fun x y θ hi hl hm => ⟨hi, hl, IwahoriModel.AdelicLattices.LieEigenspaceSpecialisation.lineBundleIso_pullback_of_multiplier_one₂ x y θ hl hm⟩, ?_⟩
  intro L κ _ _ s X hs hu hk
  have hd := IwahoriModel.AdelicLattices.LieEigenspaceSpecialisation.sep_s s hu
  have hl := IwahoriModel.AdelicLattices.LieEigenspaceSpecialisation.l_zero L s hs
  have hW := fun j d Dα h => IwahoriModel.AdelicLattices.LieEigenspaceSpecialisation.lieAlgebraPart_eq_eigenspace K L s hs hd X j d Dα h
  obtain ⟨d, Dv, hD, hr⟩ := hk
  refine ⟨((hR D.O D.I L D.g κ hl X).1 d fun w => (hH D.O D.I L D.g κ w X D.g_pos D.rk)).1 fun w => ?_, hW⟩
  rw [hW w d _ (hD _)]
  have := hr w (IsLocalRing.closedPoint κ)
  rwa [Module.rankAtStalk_eq_finrank_of_free] at this

end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence
open _root_.MiddleDegreeVanishing (GenericallyEtaleCorrespondence)
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
open _root_.IwahoriModel.SG
namespace AmbientCorrespondenceLifts
attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc pullback.lift_snd_assoc
  IsPullback.lift_fst IsPullback.lift_snd IsPullback.lift_fst_assoc IsPullback.lift_snd_assoc
section
variable {A S B' B C T : SmallScheme₄} {a : A ⟶ S} {fA : A ⟶ B'} {fS : S ⟶ B} {b : B' ⟶ B}
  {c₁ c₂ : C ⟶ S} {bT : T ⟶ C} {t₁ t₂ : T ⟶ A}
theorem isPullback_other_leg (sq : IsPullback a fA fS b) (ov : c₁ ≫ fS = c₂ ≫ fS) (ovT : t₁ ≫ fA = t₂ ≫ fA)
    (hb : IsPullback bT t₂ c₂ a) (h1 : t₁ ≫ a = bT ≫ c₁) : IsPullback bT t₁ c₁ a := by
  have h := hb.paste_vert sq
  rw [← ov, ← ovT] at h
  exact h.of_bot h1.symm sq
theorem fin_lift (sq : IsPullback a fA fS b) (ov : c₁ ≫ fS = c₂ ≫ fS) (ovT : t₁ ≫ fA = t₂ ≫ fA)
    (hb : IsPullback bT t₂ c₂ a) (h1 : t₁ ≫ a = bT ≫ c₁) (hf : IsFinite (pullback.lift c₁ c₂ ov)) :
    IsFinite (pullback.lift t₁ t₂ ovT) := by
  let μ : pullback fA fA ⟶ pullback fS fS := pullback.lift (pullback.fst _ _ ≫ a) (pullback.snd _ _ ≫ a)
    (by simp only [Category.assoc, sq.w, pullback.condition_assoc])
  have hc : bT ≫ pullback.lift c₁ c₂ ov = pullback.lift t₁ t₂ ovT ≫ μ := by
    apply pullback.hom_ext <;> simp [μ, h1, hb.w]
  have P : IsPullback bT (pullback.lift t₁ t₂ ovT) (pullback.lift c₁ c₂ ov) μ := by
    refine ⟨⟨hc⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s => hb.lift s.fst (s.snd ≫ pullback.snd _ _) ?_) (fun s => hb.lift_fst _ _ _) ?_ ?_⟩⟩
    · have := congr($(s.condition) ≫ pullback.snd _ _)
      simpa [μ] using this
    · intro s
      have e₁ := congr($(s.condition) ≫ pullback.fst _ _)
      simp only [Category.assoc, pullback.lift_fst, μ] at e₁
      apply pullback.hom_ext
      · apply sq.hom_ext
        · simp [h1, e₁]
        · simp [ovT, pullback.condition]
      · simp
    · intro s m h₁ h₂
      apply hb.hom_ext
      · simpa using h₁
      · simp [← h₂]
  exact MorphismProperty.of_isPullback P hf
end
variable (c : Cy)
theorem specMap_algebraMap_comp_generic : spm (algebraMap c.𝒪 c.Ω) ≫ spm c.r = spm c.sΩ := by
  rw [← Spec.map_comp]; rfl
theorem eq_gen {y₁ y₂ : Sp c.𝒪 ⟶ c.S.X} (h₁ : y₁ ≫ c.S.f = y₂ ≫ c.S.f)
    (h : spm c.𝒪.subtype ≫ y₁ = spm c.𝒪.subtype ≫ y₂) : y₁ = y₂ := by
  have := c.proj.isProper
  have hu := (_root_.UnitaryShimuraModels.ReductionValuativeLifting.existsUnique_valuative_lift c.𝒪 c.fb (spm c.𝒪.subtype ≫ y₁ ≫ c.j) (y₁ ≫ c.S.f)
    (by simp [c.jf])).unique (y₁ := y₁ ≫ c.j) (y₂ := y₂ ≫ c.j)
    ⟨by simp [c.jf], by simp⟩ ⟨by simp [c.jf, h₁], by simp [reassoc_of% h]⟩
  exact (cancel_mono c.j).1 hu
theorem alg_sΩ : letI := c.sΩ.toAlgebra; Algebra.IsAlgebraic c.O₀ c.Ω := by
  let _ := c.sΩ.toAlgebra
  refine ⟨fun x => (c.alg x).of_ringHom_of_comp_eq c.sΩ.rangeRestrict (RingHom.id _)
    c.sΩ.rangeRestrict_surjective Function.injective_id ?_⟩
  rfl
variable {c} {w : c.D.I} {j : ℕ} (J : HeckeCorrespondenceScheme c.toCx w j)
theorem lift_closed (hp : IsProper J.c₂) (z : Sp c.κ ⟶ J.C) (hz : z ≫ J.c₂ ≫ c.S.f = spm c.sκ) :
    ∃ y : Sp c.𝒪 ⟶ J.C, y ≫ J.c₂ ≫ c.S.f = spm c.r ∧ spm (residue c.𝒪) ≫ y = z := by
  let _ := c.sΩ.toAlgebra
  have := J.flat
  have : LocallyOfFiniteType c.S.f := by
    have := c.proj.isProper
    rw [← c.jf]; infer_instance
  have hinj : Function.Injective c.sΩ := Subtype.val_injective.comp c.rinj
  have : FaithfulSMul c.O₀ c.Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have := alg_sΩ c
  have hg := ((_root_.UnitaryShimuraModels.clos_holds c.O₀ (FractionRing c.O₀)).2 J.C _ (J.c₂ ≫ c.S.f) _ _
    (IsPullback.of_hasPullback _ (spm (algebraMap c.O₀ (FractionRing c.O₀))))).2.1 (z (closedPoint _))
  exact _root_.UnitaryShimuraModels.specL_holds c.O₀ c.Ω c.𝒪 c.r rfl J.C (J.c₂ ≫ c.S.f) z hz hg
theorem exists_baseChangeHeckeCorr (hp : IsProper J.c₁ ∧ IsProper J.c₂) (het : ∀ (Ce : SmallScheme₄) (gC : Ce ⟶ J.C) (d : Ce ⟶ c.A.Xe),
    IsPullback gC d J.c₂ (c.A.g ≫ c.a) → IsFinite d ∧ Etale d) : ∃ T : GenericallyEtaleCorrespondence c.A, IsBaseChangeHeckeCorr J T := by
  have hb := IsPullback.of_hasPullback J.c₂ c.a
  obtain ⟨h₁, h₂⟩ := hp
  have hw : (pullback.fst J.c₂ c.a ≫ J.c₁) ≫ c.S.f = (pullback.snd J.c₂ c.a ≫ c.A.f) ≫ spm c.r := by
    simp only [Category.assoc, J.ov, ← c.sq.w]
    rw [← Category.assoc, hb.w, Category.assoc]
  have e₁ := c.sq.lift_fst _ _ hw
  have ov := c.sq.lift_snd _ _ hw
  have L := isPullback_other_leg c.sq J.ov ov hb e₁
  have Q := IsPullback.of_hasPullback (pullback.snd J.c₂ c.a) c.A.g
  obtain ⟨f, e⟩ := het _ _ _ (Q.paste_horiz hb)
  have hd : (pullback.fst (pullback.snd J.c₂ c.a) c.A.g ≫ c.sq.lift _ _ hw) ≫ c.A.f =
      (pullback.snd (pullback.snd J.c₂ c.a) c.A.g ≫ c.A.fe) ≫ spm (algebraMap c.𝒪 c.Ω) := by
    rw [Category.assoc, ov, ← Category.assoc, Q.w, Category.assoc, Category.assoc, c.A.sqe.w]
  exact ⟨{ C := _, c₁ := c.sq.lift _ _ hw, c₂ := pullback.snd J.c₂ c.a, ov := ov,
           fin := fin_lift c.sq J.ov ov hb e₁ J.fin, pr₁ := MorphismProperty.of_isPullback L h₁,
           pr₂ := MorphismProperty.of_isPullback hb h₂, Ce := _, gC := pullback.fst _ c.A.g,
           d₁ := c.A.sqe.lift _ _ hd, d₂ := pullback.snd _ c.A.g, sq₂ := Q, w₁ := c.A.sqe.lift_fst _ _ hd,
           fin₂ := f, et₂ := e }, _, hb, e₁⟩
theorem pts_f (x : c.A.Pts) : x.1 ≫ c.A.i ≫ c.A.f = spm (residue c.𝒪) := by
  rw [c.A.sqs.w, ← Category.assoc, x.2, Category.id_comp]
theorem rel_iff {T : GenericallyEtaleCorrespondence c.A} (hT : IsBaseChangeHeckeCorr J T) (x' x : c.A.Pts) : T.Rel x' x ↔
    ∃ z : Sp c.κ ⟶ J.C, z ≫ J.c₁ = x'.1 ≫ c.ia ∧ z ≫ J.c₂ = x.1 ≫ c.ia := by
  obtain ⟨b, hb, e₁⟩ := hT
  constructor
  · rintro ⟨z, h₁, h₂⟩
    exact ⟨z ≫ b, by rw [Category.assoc, ← e₁, reassoc_of% h₁], by rw [Category.assoc, hb.w, reassoc_of% h₂]⟩
  · rintro ⟨z, h₁, h₂⟩
    have hl : z ≫ J.c₂ = (x.1 ≫ c.A.i) ≫ c.a := by simpa using h₂
    refine ⟨hb.lift z _ hl, ?_, hb.lift_snd _ _ hl⟩
    apply c.sq.hom_ext
    · rw [Category.assoc, e₁, hb.lift_fst_assoc, h₁]; simp
    · rw [Category.assoc, T.ov, hb.lift_snd_assoc]; simp [pts_f]
theorem lifts_eq (hp : IsProper J.c₂) {T : GenericallyEtaleCorrespondence c.A} (hT : IsBaseChangeHeckeCorr J T) (y : c.A.Lifts) :
    ∃ e : {z : Sp c.𝒪 ⟶ T.C // z ≫ T.c₂ = y.1} ≃
        {z : Sp c.Ω ⟶ J.C // z ≫ J.c₂ = spm c.𝒪.subtype ≫ y.1 ≫ c.a},
      ∀ z (y' : c.A.Lifts), z.1 ≫ T.c₁ = y'.1 ↔ (e z).1 ≫ J.c₁ = spm c.𝒪.subtype ≫ y'.1 ≫ c.a := by
  obtain ⟨b, hb, e₁⟩ := hT
  have hz : ∀ z : {z : Sp c.𝒪 ⟶ T.C // z ≫ T.c₂ = y.1}, (z.1 ≫ b) ≫ J.c₂ = y.1 ≫ c.a := fun z => by
    rw [Category.assoc, hb.w, reassoc_of% z.2]
  let F : {z : Sp c.𝒪 ⟶ T.C // z ≫ T.c₂ = y.1} →
      {z : Sp c.Ω ⟶ J.C // z ≫ J.c₂ = spm c.𝒪.subtype ≫ y.1 ≫ c.a} :=
    fun z => ⟨spm c.𝒪.subtype ≫ z.1 ≫ b, by rw [Category.assoc, hz z]⟩
  have inj : Function.Injective F := fun z z' h => Subtype.ext (hb.hom_ext
    ((_root_.UnitaryShimuraModels.ReductionValuativeLifting.existsUnique_valuative_lift c.𝒪 J.c₂ (F z).1 (y.1 ≫ c.a) (F z).2).unique ⟨hz z, rfl⟩
      ⟨hz z', (congrArg Subtype.val h).symm⟩) (z.2.trans z'.2.symm))
  have surj : Function.Surjective F := fun u => by
    obtain ⟨y₀, ⟨h₁, h₂⟩, -⟩ := _root_.UnitaryShimuraModels.ReductionValuativeLifting.existsUnique_valuative_lift c.𝒪 J.c₂ u.1 (y.1 ≫ c.a) u.2
    exact ⟨⟨hb.lift y₀ y.1 h₁, hb.lift_snd _ _ h₁⟩, Subtype.ext (by simp [F, h₂])⟩
  refine ⟨Equiv.ofBijective F ⟨inj, surj⟩, fun z y' => ⟨fun h => ?_, fun h => ?_⟩⟩
  · change (spm c.𝒪.subtype ≫ z.1 ≫ b) ≫ J.c₁ = _
    rw [← h]; simp [e₁]
  · change (spm c.𝒪.subtype ≫ z.1 ≫ b) ≫ J.c₁ = _ at h
    have hf : z.1 ≫ T.c₁ ≫ c.A.f = y'.1 ≫ c.A.f := by
      rw [T.ov, reassoc_of% z.2, y.2, y'.2]
    refine c.sq.hom_ext (eq_gen c ?_ ?_) (by simpa using hf)
    · simp only [Category.assoc, c.sq.w]; rw [reassoc_of% hf]
    · simpa [e₁] using h
end AmbientCorrespondenceLifts
end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence
theorem ambEx : AmbientSchemeExists := AmbientCorrespondenceLifts.ambientSchemeExists₂
theorem heckeCorrIntegralPoints_of_proper_of_finiteEtale (hP : HeckeCorrLegsProper) (hE : HeckeCorrLegsFiniteEtale) : HeckeCorrIntegralPoints := by
  intro c w j J E _ _ v lw h1 h4
  obtain ⟨p₁, p₂⟩ := hP c.toCx w j J
  refine ⟨AmbientCorrespondenceLifts.exists_baseChangeHeckeCorr J ⟨p₁, p₂⟩ fun Ce gC d h => ?_, fun T hT => ⟨AmbientCorrespondenceLifts.rel_iff J hT, AmbientCorrespondenceLifts.lifts_eq J p₂ hT⟩,
    AmbientCorrespondenceLifts.lift_closed J p₂, fun z y _ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have pb := c.A.sqe.paste_horiz c.sq
    rw [AmbientCorrespondenceLifts.specMap_algebraMap_comp_generic] at pb
    exact hE c.toCx w j J E v lw c.Ω c.sΩ c.A.Xe Ce (c.A.g ≫ c.a) c.A.fe gC d h1 h4
      (Subtype.val_injective.comp c.rinj) pb (Or.inl h)
  · obtain ⟨z', ⟨a, b⟩, u⟩ := _root_.UnitaryShimuraModels.ReductionValuativeLifting.existsUnique_valuative_lift c.𝒪 J.c₂ z y h
    exact ⟨z', ⟨b, a⟩, fun q hq => u q ⟨hq.2, hq.1⟩⟩
  · obtain ⟨z', ⟨a, b⟩, u⟩ := _root_.UnitaryShimuraModels.ReductionValuativeLifting.existsUnique_valuative_lift c.𝒪 J.c₁ z y h
    exact ⟨z', ⟨b, a⟩, fun q hq => u q ⟨hq.2, hq.1⟩⟩
end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace IwahoriModel.ModuliPoints.IsogenyCompositionLemmas
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom orderActionOnPoints IsFrob)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel _root_.IwahoriModel.IsogenyCorrespondence

theorem specMap_comp₅ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (φ : A →+* B) (ψ : B →+* C) :
    spm ψ ≫ spm φ = spm (ψ.comp φ) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

end IwahoriModel.ModuliPoints.IsogenyCompositionLemmas
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace IwahoriModel.ModuliPoints.IsogenyCompositionLemmas
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom orderActionOnPoints IsFrob)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel _root_.IwahoriModel.IsogenyCorrespondence

section pmap
variable {R : Type} [CommRing R] {g : ℕ} {X : AbS R g} {A B C : Type} [CommRing A] [Algebra R A] [CommRing B]
  [Algebra R B] [CommRing C] [Algebra R C]

theorem pmap_val (h : A →ₐ[R] B) (x : X.P A) : (P.map X h x).1 = spm h.toRingHom ≫ x.1 := rfl

theorem pmap_id (x : X.P A) : P.map X (AlgHom.id R A) x = x := by
  apply Subtype.ext
  rw [pmap_val]
  have : spm (AlgHom.id R A).toRingHom = 𝟙 _ := Spec.map_id _
  rw [this, Category.id_comp]

theorem pmap_comp (h₂ : B →ₐ[R] C) (h₁ : A →ₐ[R] B) (x : X.P A) :
    P.map X (h₂.comp h₁) x = P.map X h₂ (P.map X h₁ x) := by
  apply Subtype.ext
  rw [pmap_val, pmap_val, pmap_val, ← Category.assoc, IwahoriModel.ModuliPoints.IsogenyCompositionLemmas.specMap_comp₅]
  rfl

end pmap
end IwahoriModel.ModuliPoints.IsogenyCompositionLemmas
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace IwahoriModel.ModuliPoints.OrdinaryConjugatePlace
open _root_.MiddleDegreeVanishing (lc)
open _root_.MiddleDegreeVanishing (lc)
open _root_.IwahoriModel _root_.IwahoriModel.IsogenyCorrespondence _root_.IwahoriModel.SG

theorem ord_conj (rl : ReductionSystemExists) (rs : ReductionSystemSubspaces) (hn : NilCalc) (oa : ObjAt) (lc : LevelStructureCalculus) (c : Cy) (w : c.D.I)
    {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E} (lw : PELLocalDataAtPlace c.D c.L w v) {x : c.A.Pts} {u : NaiveModuliObject c.i c.κ}
    (h : c.AtK x u) : c.L.IsOrdinaryAtPlace₂ w (toAbelianSchemeWithAction u) ↔ c.L.IsOrdinaryAtPlace₂ (c.L.c w) (toAbelianSchemeWithAction u) := by
  obtain ⟨R⟩ := rl c w E v lw
  obtain ⟨y, rfl⟩ := IwahoriModel.ModuliPoints.InfiniteLevelPointLifts.pts_lift c x
  obtain ⟨q, hq⟩ := IwahoriModel.ModuliPoints.InfiniteLevelPointLifts.lift_p c oa lc y
  obtain ⟨p, -, rfl⟩ := R.surj y q hq
  have e := (rs _ _ c.L _ c.κ E v w c.i.t R.sys (IwahoriModel.ModuliPoints.ClosedPointObjects.lz c) lw.deg c.ht p).2.2.2.1
  have a := IwahoriModel.ModuliPoints.ClosedPointObjects.str_iff oa hn h (R.holds_at_field p)
  exact (a w).1.symm.trans (e.trans (a (c.L.c w)).1)
end IwahoriModel.ModuliPoints.OrdinaryConjugatePlace
namespace IwahoriModel.IsogenyCorrespondence
open _root_.MiddleDegreeVanishing (lc)
theorem ordSymC (rl : ReductionSystemExists) (rs : ReductionSystemSubspaces) (hn : NilCalc) (oa : ObjAt) (lc : IwahoriModel.SG.LevelStructureCalculus) : OrdSymC := by
  intro c w x u h
  obtain ⟨E, _, _, v, ⟨lw⟩⟩ := c.lws w
  exact IwahoriModel.ModuliPoints.OrdinaryConjugatePlace.ord_conj rl rs hn oa lc c w lw h
end IwahoriModel.IsogenyCorrespondence
end
end
