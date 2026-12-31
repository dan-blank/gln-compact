import Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.StrongMultiplicityOne
import Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Functoriality.SmallRank.ClassFieldTheory.Reciprocity.HasseNormTensor
import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CompatibleSystems
import Functoriality.SmallRank.AutomorphicForms.ArthurClozel.StrongLifting
import Functoriality.SmallRank.RealGroups.LanglandsClassification.GL1Characters
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.BaseChangeRankOne
open AutomorphicRepresentationsGL AdelicSymplecticBasics WeilDeligneTheory WeilDeligneTheory.F CharactersWithLocalConditions AutomorphyLiftingStatement
open AutomorphicComparison (Rp GLv ParabolicInducedSpace IsSubquotientRep Quo)
section loc
variable {x y : Pt}
def nmP (x y : Pt) (h : x.k ≤ y.k) : y.Kˣ →* x.Kˣ := letI := (incl h).toAlgebra; Units.map (nmL x.v y.v)
theorem ovP (h : x.IsLocalExtension y) : letI := (incl h.1).toAlgebra; y.v ∈ placesOver₃ y.k x.v :=
  letI := (incl h.1).toAlgebra; mem_placesOver_iff₃.2 (WeilDeligneTheory.F.liesOver_inclusion_of_le h)
theorem nmP_coe_eq_norm (h : x.IsLocalExtension y) (b) : (nmP x y h.1 b : x.K) = x.nm y b := by
  let _ := (incl h.1).toAlgebra
  obtain ⟨f, hf⟩ := exists_completion_hom_of_mem_plOv (ovP h)
  rw [WeilDeligneTheory.F.localNorm_eq₂ h.1 hf, ← localNorm_eq hf]; rfl
theorem continuous_nmP (h : x.IsLocalExtension y) : Continuous (nmP x y h.1) :=
  letI := (incl h.1).toAlgebra; Continuous.units_map _ (continuous_localNorm (ovP h))
theorem norm_nmP_eq_qv_zpow (h : x.IsLocalExtension y) {b : y.Kˣ} {j : ℤ} (e : ‖b.val‖ = SymplecticTransfer.qv y.v ^ j) :
    ‖(nmP x y h.1 b).val‖ = SymplecticTransfer.qv x.v ^ (relativeResidueDegree₂ x.k y.k x.P * j) := by
  obtain ⟨s, f, -, q, d, -⟩ := wlf.weil.sub x y h
  obtain ⟨w, rfl⟩ := wlf.rc.surj y b
  have hw : w.1 ∈ x.W := (s.le w.2).1
  have := (SymplecticTransfer.norm_of_val _ (wlf.rc.val y w)).symm.trans e
  rw [zpow_right_inj₀ (SymplecticTransfer.residueCard_pos₃ _) (SymplecticTransfer.one_lt_residueCard₇ _).ne'] at this
  rw [nmP_coe_eq_norm h, ← wlf.rc.norm x y h ⟨w, hw⟩ w rfl, SymplecticTransfer.norm_of_val _ (wlf.rc.val x _), d _ w.2, this,
    GaloisRepresentationBasics.relativeResidueDegree_eq_of_pow (k' := y.k) (f := f) (by rw [← q, Pt.q, h.2])]
theorem ur_norm_of_ur (h : x.IsLocalExtension y) {c : x.Kˣ →* ℂˣ} (u : IsUnramifiedLocalChar (v := x.v) c) : IsUnramifiedLocalChar (v := y.v) (c.comp (nmP x y h.1)) ∧
    c (nmP x y h.1 (SymplecticTransfer.unif y.v)) = c (SymplecticTransfer.unif x.v) ^ relativeResidueDegree₂ x.k y.k x.P :=
  ⟨fun b hb => u _ (by simpa using norm_nmP_eq_qv_zpow h (b := b) (j := 0) (by simpa using hb)),
    (u.val (k := relativeResidueDegree₂ x.k y.k x.P) (by
      simpa using norm_nmP_eq_qv_zpow h (j := -1) ((SymplecticTransfer.norm_unif _).trans (_root_.zpow_neg_one _).symm))).trans (zpow_natCast _ _)⟩
end loc
variable {k k' : Fld} [NumberField k] [NumberField k']
def heckeCharCompNorm (h : k ≤ k') (χ : Hecke k) : Hecke k' := letI := (incl h).toAlgebra; χ.nm k'
theorem lePt (h : k ≤ k') (P hP) : (ptk k P hP).IsLocalExtension (ptk k' P hP) := ⟨h, rfl⟩
theorem heckeCharCompNorm_loc (h : k ≤ k') (χ : Hecke k) (P hP) : (heckeCharCompNorm h χ).loc (ptk k' P hP).v =
    (χ.loc (ptk k P hP).v).comp (nmP (ptk k P hP) (ptk k' P hP) h) :=
  letI := (incl h).toAlgebra; MonoidHom.ext fun b => χ.hecke_norm_local (L := k') (ovP (lePt h P hP)) b
section cj
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
def cjH (σ : K ≃+* K) (χ : Hecke K) : Hecke K :=
  ⟨χ.χ.comp (ideleConjHom σ), χ.cont.comp (continuous_ideleConj σ), fun a => (congrArg χ.χ (ideleConj_principal σ a)).trans (χ.triv _)⟩
theorem cusp_conj_eq_cjH_cusp (σ : K ≃+* K) (χ : Hecke K) : χ.cusp.cj σ = (cjH σ χ).cusp := Subtype.ext (by
  rw [ArthurClozelStrongLifting.cusp_conj_val]
  show Submodule.map _ (Submodule.span _ _) = Submodule.span _ _
  rw [Submodule.map_span, Set.image_singleton]
  congr 2; funext g; exact congrArg (fun x => (χ.χ x : ℂ)) (adelicDet_adelicTransport σ g))
theorem ecp_eq_ecp_fst_one (x : IdeleGroup₃ K) (τ) : embeddingComponent x τ = embeddingComponent (x.1, 1) τ := by
  rw [← mul_one (embeddingComponent (x.1, 1) τ), ← embeddingComponent_eq_one_of_fst_eq_one (x := (1, x.2)) rfl τ, ← embeddingComponent_mul, Prod.mk_mul_mk, mul_one, one_mul]
theorem ecp_cjI_eq_ecp_comp (σ : K ≃+* L) (x : IdeleGroup₃ K) (φ) : embeddingComponent (cjI σ x) φ = embeddingComponent x (φ.comp σ.toRingHom) := by
  have := inf_ind (p := fun x => embeddingComponent (cjI σ x) φ = embeddingComponent x (φ.comp σ.toRingHom))
    (isClosed_eq ((continuous_embeddingComponent φ).comp (continuous_ideleConj σ)) (continuous_embeddingComponent _)) (fun a => by
      rw [← ecp_eq_ecp_fst_one, ecp_eq_ecp_fst_one]
      refine Eq.trans ?_ (Units.ext ((congrArg (fun x => (embeddingComponent x φ : ℂ)) (ideleConj_principal σ a)).trans
        ((embeddingComponent_ratI _ _).trans (embeddingComponent_ratI a (φ.comp σ.toRingHom)).symm)))
      exact (ecp_eq_ecp_fst_one _ _).symm) x.1
  rw [ecp_eq_ecp_fst_one x, ← this, ecp_eq_ecp_fst_one, ecp_eq_ecp_fst_one (cjI σ (x.1, 1))]; rfl
variable [Algebra K L]
theorem continuous_ev_finiteAdeleNorm (v : AdelicSymplecticBasics.Pl K) : Continuous fun x : FiniteAdeles₄ L => ev v (finiteAdeleNorm₂ K x) :=
  continuous_finsetProd _ fun w hw => (continuous_localNorm hw).comp (ev_cont w)
theorem ideleNorm_conj (g : L ≃ₐ[K] L) (x : IdeleGroup₃ L) : nmI K (cjI g.toRingEquiv x) = nmI K x := by
  classical
  refine idele_ext_embeddingComponent (fun τ => ?_) ?_
  · rw [embeddingComponent_nmI, embeddingComponent_nmI]
    refine Fintype.prod_equiv ⟨fun φ => φ.comp g.toRingEquiv.toRingHom, fun φ => φ.comp g.symm.toRingEquiv.toRingHom,
      fun φ => by ext; simp, fun φ => by ext; simp⟩ _ _ fun φ => ?_
    rw [ecp_cjI_eq_ecp_comp]
    exact if_congr (iff_of_eq (congrArg (· = τ) (by ext; simp))) rfl rfl
  · rw [relativeIdeleNorm_finite, relativeIdeleNorm_finite]
    refine Units.ext (ext_ev fun v => congrFun (ring_ext ((continuous_ev_finiteAdeleNorm v).comp (continuous_finiteAdeleTransport (σ := g.toRingEquiv))) (continuous_ev_finiteAdeleNorm v) fun a => ?_) _)
    rw [Function.comp, finiteAdeleTransport_algebraMap, finiteAdeleNorm_algebraMap, finiteAdeleNorm_algebraMap]
    exact congrArg (fun z => ev v (algebraMap K _ z)) (Algebra.norm_eq_of_algEquiv g a)
end cj
variable {d : ℕ} {σ : k' ≃+* k'} {η : Hecke k}
def aut (C : CyclicExtensionNormCharacter k k' d σ η) : letI := (incl C.le).toAlgebra; k' ≃ₐ[k] k' :=
  letI := (incl C.le).toAlgebra; AlgEquiv.ofRingEquiv (f := σ) fun a => (C.fix _).2 a.2
theorem unitary_heckeCharCompNorm (h : k ≤ k') {χ : Hecke k} (u : χ.cusp.Unitary) : (heckeCharCompNorm h χ).cusp.Unitary :=
  (Hecke.unitary_iff _).2 fun _ => χ.unitary_iff.1 u _
theorem cyc_gal (C : CyclicExtensionNormCharacter k k' d σ η) : letI := (incl C.le).toAlgebra
    IsGalois k k' ∧ (∀ x, x ∈ Subgroup.zpowers (aut C)) ∧ orderOf (aut C) = d ∧ AbG k k' ∧
      ClassFieldsTheory.IsCyclicQuotient₂ (Gal k) (Gal k') ∧ (Gal k').relIndex (Gal k) = d := by
  let _ := (incl C.le).toAlgebra
  have : FiniteDimensional k k' := Module.Finite.of_restrictScalars_finite ℚ k k'
  have fx : IntermediateField.fixedField (Subgroup.zpowers (aut C)) = ⊥ := eq_bot_iff.2 fun a ha =>
    IntermediateField.mem_bot.2 ⟨⟨a, (C.fix a).1 (ha ⟨_, Subgroup.mem_zpowers _⟩)⟩, rfl⟩
  have : IsGalois k k' := IsGalois.of_fixedField_eq_bot _ _ (eq_bot_iff.2 (fx ▸ IntermediateField.fixedField_le le_top))
  have hs : ∀ x, x ∈ Subgroup.zpowers (aut C) := fun x => by
    rw [← IntermediateField.fixingSubgroup_fixedField (Subgroup.zpowers (aut C)), fx,
      IntermediateField.fixingSubgroup_bot]; trivial
  have cy : IsCyclic (k' ≃ₐ[k] k') := ⟨_, hs⟩
  have o : orderOf (aut C) = d := C.ord ▸ (orderOf_injective (MulSemiringAction.toRingAut (k' ≃ₐ[k] k') k')
    (fun a b e => AlgEquiv.ext fun z => RingEquiv.congr_fun e z) (aut C)).symm
  obtain ⟨ρ, rs, rk⟩ := ClassFieldsTheory.I.res_hom (K := k) (M := k') (RingEquiv.refl k) (RingEquiv.refl k') fun _ => rfl
  refine ⟨this, hs, o, ⟨C.le, inferInstance, fun a ha b hb => ?_⟩, ?_, ?_⟩
  · have := (rk (⟨a, ha⟩ * ⟨b, hb⟩ * (⟨a, ha⟩ : Gal k)⁻¹ * (⟨b, hb⟩ : Gal k)⁻¹)).1 (by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv]; exact ClassFieldsTheory.I.cyc_comm _ _)
    rwa [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inv] at this
  · obtain ⟨s, e⟩ := rs (aut C)
    refine ⟨s, s.2, fun g hg => ?_⟩
    obtain ⟨n, hn⟩ := hs (ρ ⟨g, hg⟩)
    have := (rk ((s ^ n)⁻¹ * ⟨g, hg⟩)).1 (by rw [map_mul, map_inv, map_zpow, inv_mul_eq_one, e]; exact hn)
    rw [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow] at this
    exact ⟨n, this⟩
  · rw [index_Gal C.le]
    exact (IsGalois.card_aut_eq_finrank _ _).symm.trans ((orderOf_eq_card_of_forall_mem_zpowers hs).symm.trans o)
theorem ker_eq (C : CyclicExtensionNormCharacter k k' d σ η) : η.χ.ker = ClassFieldsTheory.IdeleNormGroup k k' ∧ IsOpen (η.χ.ker : Set (IdeleGroup₃ k)) := by
  have := ClassFieldsTheory.normGroup_properties (ClassFieldsTheory.locUnr ClassFieldsTheory.herbrandQuotientProperties_holds) k k' inferInstance (ClassFieldsTheory.I.ab_over (cyc_gal C).2.2.2.1)
  have e : η.χ.ker = ClassFieldsTheory.IdeleNormGroup k k' := Subgroup.ext fun a => (C.ker a).trans (this.2 a).symm
  exact ⟨e, e ▸ this.1⟩
end LocalCoefficients.BaseChangeRankOne
namespace LocalCoefficients
open AutomorphicRepresentationsGL BaseChangeRankOne
theorem BaseChangeRankOne.not_fix {k k' : CharactersWithLocalConditions.Fld} [NumberField k] [NumberField k'] {d σ η} (C : CyclicExtensionNormCharacter k k' d σ η) (p : d.Prime)
    (π : Cusp k (Fin 1)) : ¬ LocalHarmonicAnalysis.CuspIsometricEquivalent π (π.tw η) := fun h => by
  obtain ⟨χ, rfl⟩ := exists_hecke π
  have e := Hecke.hecke_cusp_injective ((unitaryIso_iff_eq_rankOne.1 h).trans (χ.cusp_tw η))
  obtain ⟨-, -, -, ab, c, i⟩ := cyc_gal C
  have := ClassFieldsTheory.firstInequality_holds k k' ab c
  rw [i, ← (ker_eq C).1, show η.χ.ker = ⊤ from eq_top_iff.2 fun a _ =>
    left_eq_mul.1 (congrArg (fun z : Hecke k => z.χ a) e), Subgroup.index_top] at this
  exact p.one_lt.not_ge this
end LocalCoefficients
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.BaseChangeRankOne
open AutomorphicRepresentationsGL AdelicSymplecticBasics WeilDeligneTheory WeilDeligneTheory.F CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicRepresentationsGL.ShintaniLocalBaseChange
open AutomorphicComparison (Rp GLv ParabolicInducedSpace IsSubquotientRep Quo)
theorem algebraNorm_invariant_and_eq_prod_pow {A B : Type} [Field A] [Field B] [Algebra A B] [FiniteDimensional A B] (τ : B ≃+* B)
    (fix : ∀ b, τ b = b ↔ b ∈ (algebraMap A B).range) (x : B) : Algebra.norm A (τ x) = Algebra.norm A x ∧
    algebraMap A B (Algebra.norm A x) = ∏ i ∈ Finset.range (orderOf τ), (τ ^ i) x := by
  classical
  let g : B ≃ₐ[A] B := AlgEquiv.ofRingEquiv (f := τ) fun a => (fix _).2 ⟨a, rfl⟩
  have fx : IntermediateField.fixedField (Subgroup.zpowers g) = ⊥ := eq_bot_iff.2 fun a ha =>
    IntermediateField.mem_bot.2 ((fix a).1 (ha ⟨_, Subgroup.mem_zpowers _⟩))
  have : IsGalois A B := IsGalois.of_fixedField_eq_bot _ _ (eq_bot_iff.2 (fx ▸ IntermediateField.fixedField_le le_top))
  have hs : ∀ x, x ∈ Subgroup.zpowers g := fun x => by
    rw [← IntermediateField.fixingSubgroup_fixedField (Subgroup.zpowers g), fx,
      IntermediateField.fixingSubgroup_bot]; trivial
  have o : orderOf τ = orderOf g := orderOf_injective (MulSemiringAction.toRingAut (B ≃ₐ[A] B) B)
    (fun a b e => AlgEquiv.ext fun z => RingEquiv.congr_fun e z) g
  refine ⟨Algebra.norm_eq_of_algEquiv g x, ?_⟩
  rw [Algebra.norm_eq_prod_automorphisms, ← IsCyclic.image_range_card hs,
    ← orderOf_eq_card_of_forall_mem_zpowers hs, o, Finset.prod_image]
  · exact Finset.prod_congr rfl fun i _ =>
      RingEquiv.congr_fun (map_pow (MulSemiringAction.toRingAut (B ≃ₐ[A] B) B) g i) x
  · rw [Finset.coe_range]; exact pow_injOn_Iio_orderOf
section
variable {K : Type} [Field K] [NumberField K] {v : AdelicSymplecticBasics.Pl K} {ρ : Rp (GLv (Fin 1) v)} {c : (Fv K v)ˣ →* ℂˣ}
theorem One.exists_bijective_linear_functional (h : One ρ c) : ∃ Λ : ρ.Y →ₗ[ℂ] ℂ, Function.Bijective Λ := by
  have := h.fd
  let e := LinearEquiv.ofFinrankEq ρ.Y ℂ (h.2.trans (Module.finrank_self ℂ).symm)
  exact ⟨e.toLinearMap, e.bijective⟩
theorem isWhittakerFunctional_rank_one (θ) (Λ : ρ.Y →ₗ[ℂ] ℂ) : WhF ρ θ Λ := fun u hu y => by
  obtain rfl : u = 1 := Units.ext (Matrix.ext fun i j => hu i j (Subsingleton.elim j i).le)
  rw [SymplecticTransfer.supA, Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    if_neg fun q => q.lt.ne (Subsingleton.elim _ _)]
  simp
theorem One.ne (h : One ρ c) {Λ : ρ.Y →ₗ[ℂ] ℂ} (b : Function.Bijective Λ) : Λ ≠ 0 := fun e => by
  obtain ⟨y, hy⟩ := b.2 1
  simp [e] at hy
theorem One.gen (h : One ρ c) (ψ) : Generic ρ ψ := by
  obtain ⟨Λ, b⟩ := h.exists_bijective_linear_functional
  obtain ⟨y, hy⟩ := b.2 1
  exact ⟨_, ⟨Λ, isWhittakerFunctional_rank_one ψ Λ, y, rfl⟩, fun e => by simpa [hy] using congrFun e 1⟩
theorem One.un (h : One ρ c) : LocalHarmonicAnalysis.Ms.Un ρ.π ↔ ∀ x, ‖(c x : ℂ)‖ = 1 := by
  refine ⟨fun ⟨B, _, p, q⟩ x => ?_, fun H => ?_⟩
  · have := h.nt
    obtain ⟨y, y0⟩ := exists_ne (0 : ρ.Y)
    have := q (GeneralLinearGroup.scalar _ x) y y
    rw [h.act, det_scalar', Fintype.card_fin, pow_one, map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
      smul_smul, smul_eq_mul, mul_left_eq_self₀, or_iff_left (mt (p y) y0), Complex.mul_conj'] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast this)
  · obtain ⟨Λ, b⟩ := h.exists_bijective_linear_functional
    refine ⟨LinearMap.mk₂'ₛₗ _ _ (fun y z => starRingEnd ℂ (Λ y) * Λ z) (by simp [add_mul]) (by simp [mul_assoc])
      (by simp [mul_add]) (by simp [mul_left_comm]), ?_, fun z e => ?_, fun g y y' => ?_⟩
    · exact ⟨fun y z => by simp [mul_comm], fun y => by
        simp only [LinearMap.mk₂'ₛₗ_apply, Complex.conj_mul']; norm_cast; positivity⟩
    · exact b.1 (by simpa using e)
    · simp only [LinearMap.mk₂'ₛₗ_apply, h.act, map_smul, smul_eq_mul, map_mul]
      rw [← mul_assoc, ← mul_assoc, Complex.mul_conj', H]; simp
end
variable {x y : Pt} {f : x.K →+* y.K} {τ : y.K ≃+* y.K}
theorem nmP_invariant_and_eq_prod_of_cyclic (C : Cyc x y f τ) (b : y.Kˣ) : nmP x y C.1.1 (Units.map τ.toMonoidHom b) = nmP x y C.1.1 b ∧
    f (nmP x y C.1.1 b) = ∏ i ∈ Finset.range (orderOf τ), (τ ^ i) b := by
  let _ := f.toAlgebra
  have := fin_ext C.1.1 C.2.1
  have e := fun b => (nmP_coe_eq_norm C.1 b).trans (localNorm_eq₂ C.1.1 ((isExt_iff C.1.1).1 C.2.1) b)
  exact ⟨Units.ext ((e _).trans ((algebraNorm_invariant_and_eq_prod_pow τ C.2.2 b).1.trans (e b).symm)), (congrArg f (e b)).trans (algebraNorm_invariant_and_eq_prod_pow τ C.2.2 b).2⟩
variable {ρ : Rp (GLv (Fin 1) x.v)} {R : Rp (GLv (Fin 1) y.v)} {c : x.Kˣ →* ℂˣ} {c' : y.Kˣ →* ℂˣ}
end LocalCoefficients.BaseChangeRankOne
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology Finset
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.Lift
open AutomorphicRepresentationsGL AdelicSymplecticBasics WeilDeligneTheory WeilDeligneTheory.F CharactersWithLocalConditions AutomorphyLiftingStatement LocalCoefficients.BaseChangeRankOne
section alg
variable {R : Type} [CommRing R] (s : R →+* R) (x t : R) (d : ℕ)
def cc : R := ∏ j ∈ range d, s^[j] x
def HilbertNinetyResolvent : R := ∑ i ∈ range d, cc s x i * s^[i] t
variable {s x t d}
theorem cc_succ : cc s x (d + 1) = x * s (cc s x d) := by
  simp [cc, prod_range_succ', Function.iterate_succ_apply', mul_comm, -Function.iterate_succ]
theorem h90 (h : cc s x d = 1) (ht : s^[d] t = t) : x * s (HilbertNinetyResolvent s x t d) = HilbertNinetyResolvent s x t d := by
  have := (sum_range_succ' (fun i => cc s x i * s^[i] t) d).symm.trans (sum_range_succ _ d)
  rw [h, ht, show cc s x 0 = 1 from prod_range_zero _] at this
  refine Eq.trans ?_ (add_right_cancel this)
  simp only [HilbertNinetyResolvent, map_sum, mul_sum, map_mul, cc_succ, Function.iterate_succ_apply', mul_assoc]
variable {R' : Type} [CommRing R'] {s' : R' →+* R'} (κ : R →+* R') (h : ∀ y, κ (s y) = s' (κ y))
include h
theorem map_iterate_of_semiconj₂ (j y) : κ (s^[j] y) = s'^[j] (κ y) := (Function.Semiconj.iterate_right h j) y
theorem cc_map : κ (cc s x d) = cc s' (κ x) d := by simp only [cc, map_prod, map_iterate_of_semiconj₂ κ h]
theorem map_YY_eq : κ (HilbertNinetyResolvent s x t d) = HilbertNinetyResolvent s' (κ x) (κ t) d := by simp only [HilbertNinetyResolvent, map_sum, map_mul, map_iterate_of_semiconj₂ κ h, cc_map κ h]
end alg
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  {g : L ≃ₐ[K] L} (hg : ∀ x, x ∈ Subgroup.zpowers g)
theorem iterate_ringHom_eq_pow_apply (j a) : (g : L →+* L)^[j] a = (g ^ j) a := by rw [AlgEquiv.coe_pow]; rfl
theorem ne_Y {R F : Type} [CommRing R] [Field F] {s : R →+* R} (p : R →+* F) (i : L →+* R)
    (h : ∀ y, i ((g : L →+* L) y) = s (i y)) (x) :
    ∃ W : Submodule ℚ L, W ≠ ⊤ ∧ ∀ θ ∉ W, p (HilbertNinetyResolvent s x (i θ) (orderOf g)) ≠ 0 := by
  have := charZero_of_injective_ringHom (p.comp i).injective
  let f : L →+ F := ⟨⟨fun θ => p (HilbertNinetyResolvent s x (i θ) (orderOf g)), by simp [HilbertNinetyResolvent]⟩, fun a b => by
    simp [HilbertNinetyResolvent, ← map_iterate_of_semiconj₂ i h, mul_add, sum_add_distrib]⟩
  refine ⟨LinearMap.ker f.toRatLinearMap, fun e => ?_, fun θ n => n⟩
  let m : Fin (orderOf g) → (L →* F) := fun j => ((p.comp i).comp (g ^ j.val : L ≃ₐ[K] L)).toMonoidHom
  have := Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom L F).comp m fun a b e =>
    Fin.ext (pow_injOn_Iio_orderOf a.2 b.2 (AlgEquiv.ext fun z => (p.comp i).injective (DFunLike.congr_fun e z))))
    (fun j => p (cc s x j)) (funext fun θ => by
      have : f θ = 0 := (show θ ∈ LinearMap.ker f.toRatLinearMap from e ▸ trivial)
      rw [Pi.zero_apply, ← this]
      simp [f, m, HilbertNinetyResolvent, ← map_iterate_of_semiconj₂ i h, iterate_ringHom_eq_pow_apply, sum_range]) ⟨0, orderOf_pos g⟩
  simp [cc] at this
include hg
theorem prod_g {M : Type} [CommMonoid M] (F : (L ≃ₐ[K] L) → M) : ∏ j ∈ range (orderOf g), F (g ^ j) = ∏ h, F h :=
  prod_bij (fun j _ => g ^ j) (by simp) (fun a ha b hb e => pow_injOn_Iio_orderOf (mem_range.1 ha) (mem_range.1 hb) e)
    (fun h _ => by simpa using (mem_zpowers_iff_mem_range_orderOf).1 (hg h)) fun _ _ => rfl
theorem cc_fin (X : FiniteAdeles₄ L) (v) (w) (o : w ∈ placesOver₃ L v) : ∃ f : Fv K v →+* Fv L w,
    ev w (cc (afH g.toRingEquiv) X (orderOf g)) = f (ev v (finiteAdeleNorm₂ K X)) := by
  obtain ⟨f, hf⟩ := exists_completion_hom_of_mem_plOv o
  refine ⟨f, congrFun (ring_ext (f := fun X => ev w (cc (afH g.toRingEquiv) X (orderOf g)))
    ((ev_cont w).comp (continuous_finsetProd _ fun j _ => continuous_finiteAdeleTransport.iterate j)) (hf.1.comp (continuous_ev_finiteAdeleNorm v)) fun a => ?_) X⟩
  show _ = f (ev v (finiteAdeleNorm₂ K _))
  rw [← cc_map (s := (g : L →+* L)) (algebraMap L (FiniteAdeles₄ L)) fun y => (finiteAdeleTransport_algebraMap (σ := g.toRingEquiv) y).symm, finiteAdeleNorm_algebraMap, ev_alg, ev_alg]
  refine Eq.trans (congrArg _ ?_) (hf.2 _).symm
  simp only [cc, iterate_ringHom_eq_pow_apply]
  rw [prod_g hg fun h => h a, Algebra.norm_eq_prod_automorphisms]
def sI (g : L ≃ₐ[K] L) : ((L →+* ℂ) → ℂ) →+* ((L →+* ℂ) → ℂ) := RingHom.pi fun φ => Pi.evalRingHom _ (φ.comp g)
omit hg in
theorem iterate_sI_apply (j F φ) : (sI g)^[j] F φ = F (φ.comp (g ^ j : L ≃ₐ[K] L)) := by
  induction j generalizing φ with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', pow_succ']; exact ih _
theorem cc_inf (x : IdeleGroup₃ L) (φ) : cc (sI g) (fun φ => embeddingComponent x φ) (orderOf g) φ = embeddingComponent (nmI K x) (φ.comp (algebraMap K L)) := by
  rw [embeddingComponent_nmI, ← prod_filter, Units.coe_prod]
  simp only [cc, Finset.prod_apply, iterate_sI_apply]
  rw [prod_g hg fun h => (embeddingComponent x (φ.comp h) : ℂ)]
  refine prod_bij (fun h _ => φ.comp h) (fun h _ => mem_filter.2 ⟨mem_univ _, by ext; simp⟩)
    (fun a _ b _ e => AlgEquiv.ext fun z => φ.injective (DFunLike.congr_fun e z)) (fun ψ h => ?_) fun _ _ => rfl
  obtain ⟨σ, e⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq φ ψ (mem_filter.1 h).2.symm
  exact ⟨σ.symm, mem_univ _, e⟩
omit hg in
theorem plE_mem_plOv_iff {v w} : plE g.toRingEquiv w ∈ placesOver₃ L v ↔ w ∈ placesOver₃ (K := K) L v := by
  rw [mem_placesOver_iff₃, mem_placesOver_iff₃, show (plE g.toRingEquiv w).asIdeal.under (𝓞 K) = w.asIdeal.under (𝓞 K) from Ideal.ext fun x => by
    change RingOfIntegers.mapRingHom g.toRingEquiv.toRingHom (algebraMap _ _ x) ∈ w.asIdeal ↔ algebraMap _ _ x ∈ w.asIdeal
    rw [show RingOfIntegers.mapRingHom g.toRingEquiv.toRingHom (algebraMap _ _ x) = algebraMap _ _ x from
      RingOfIntegers.ext (g.commutes x)]]
theorem idelic_hilbertNinety_hecke_eq_one_of_norm_eq_one {χ : Hecke L} (inv : ∀ y, χ.χ (cjI g.toRingEquiv y) = χ.χ y) {x : IdeleGroup₃ L} (hx : nmI K x = 1) : χ.χ x = 1 := by
  obtain ⟨T₁, h₁⟩ := R.exists_finset_ideleComponent_mem_units₂ x
  let T := T₁ ∪ (Set.Finite.toFinset (unr_ae χ))
  let S := (T.image fun w : AdelicSymplecticBasics.Pl L => w.under (𝓞 K)).biUnion (placesOver₃ L)
  have sS : ∀ w, plE g.toRingEquiv w ∈ S ↔ w ∈ S := fun w => by simp only [S, mem_biUnion, plE_mem_plOv_iff]
  let iI : L →+* ((L →+* ℂ) → ℂ) := RingHom.pi fun φ => φ
  choose W₁ a₁ b₁ using fun w : S => ne_Y (g := g) (s := afH g.toRingEquiv) (ev w.1) (algebraMap L (FiniteAdeles₄ L))
    (fun y => (finiteAdeleTransport_algebraMap (σ := g.toRingEquiv) y).symm) x.2.val
  choose W₂ a₂ b₂ using fun φ : L →+* ℂ => ne_Y (g := g) (s := sI g) (Pi.evalRingHom _ φ) iI (fun _ => rfl) fun φ => embeddingComponent x φ
  obtain ⟨θ, hθ⟩ := (Set.ne_univ_iff_exists_notMem _).1 (Subspace.biUnion_ne_univ_of_top_notMem
    (s := univ.image W₁ ∪ univ.image W₂) (by simp [a₁, a₂]))
  simp only [Set.mem_iUnion, not_exists, mem_union, mem_image, mem_univ, true_and] at hθ
  have n₁ := fun w => b₁ w θ (hθ _ (.inl ⟨w, rfl⟩))
  have n₂ := fun φ => b₂ φ θ (hθ _ (.inr ⟨φ, rfl⟩))
  have gθ : (g : L →+* L)^[orderOf g] θ = θ := by rw [iterate_ringHom_eq_pow_apply, pow_orderOf_eq_one]; rfl
  have e₁ := h90 (s := afH g.toRingEquiv) (x := x.2.val) (t := algebraMap _ _ θ) (d := orderOf g) (ext_ev fun w => by
    obtain ⟨f, e⟩ := cc_fin hg x.2.val (w.under (𝓞 K)) w (mem_placesOver_iff₃.2 rfl)
    rw [e, show finiteAdeleNorm₂ K x.2.val = 1 from congrArg Units.val ((relativeIdeleNorm_finite x).symm.trans (congrArg Prod.snd hx))]; simp)
    (by rw [← map_iterate_of_semiconj₂ (s := (g : L →+* L)) (algebraMap L (FiniteAdeles₄ L)) fun y => (finiteAdeleTransport_algebraMap (σ := g.toRingEquiv) y).symm, gθ])
  have e₂ := h90 (s := sI g) (x := fun φ => embeddingComponent x φ) (t := iI θ) (d := orderOf g) (funext fun φ => by
    rw [cc_inf hg, hx, embeddingComponent_eq_one_of_fst_eq_one rfl]; rfl) (by rw [← map_iterate_of_semiconj₂ (s := (g : L →+* L)) iI fun _ => rfl, gθ])
  set Y₁ := HilbertNinetyResolvent (afH g.toRingEquiv) x.2.val (algebraMap _ _ θ) (orderOf g)
  let κ : ((L →+* ℂ) → ℂ) →+* ((L →+* ℂ) → ℂ) := RingHom.pi fun φ => (starRingEnd ℂ).comp (Pi.evalRingHom _ (conjugation₂ φ))
  have e₃ := map_YY_eq (s := sI g) (s' := sI g) (x := fun φ => embeddingComponent x φ) (t := iI θ) (d := orderOf g) κ fun _ => rfl
  rw [show κ (fun φ => embeddingComponent x φ) = fun φ => (embeddingComponent x φ : ℂ) from funext fun φ => by simp [κ, embeddingComponent_conj, unitsConj_val],
    show κ (iI θ) = iI θ from funext fun φ => Complex.conj_conj _] at e₃
  set Y₂ := HilbertNinetyResolvent (sI g) (fun φ => (embeddingComponent x φ : ℂ)) (iI θ) (orderOf g)
  obtain ⟨y₁, hy⟩ := exists_unit (E := L) (fun w => if w ∈ S then ev w Y₁ else 1)
    (fun w => by split_ifs with h; exacts [n₁ ⟨w, h⟩, one_ne_zero])
    (S.eventually_cofinite_notMem.mono fun w h => by simp [h])
  replace hy : ∀ w, ev w y₁.val = if w ∈ S then ev w Y₁ else 1 := hy
  obtain ⟨y, y2, rfl⟩ := exists_idele_embeddingComponent_eq (fun φ => Units.mk0 _ (n₂ φ)) (fun φ => Units.ext (by
    have := congrFun e₃ (conjugation₂ φ)
    simp only [κ, RingHom.pi_apply, RingHom.comp_apply, embeddingConj_embeddingConj] at this
    exact this.symm)) y₁
  let r := x * cjI g.toRingEquiv y * y⁻¹
  have r1 : r.1 = 1 := congrArg Prod.fst (idele_ext_embeddingComponent (x := r) (y := (1, r.2)) (fun φ => by
    have := embeddingComponent_mul r y φ
    rw [inv_mul_cancel_right, embeddingComponent_mul, ecp_cjI_eq_ecp_comp, y2, y2] at this
    rw [embeddingComponent_eq_one_of_fst_eq_one (x := (1, r.2)) rfl]
    exact mul_right_cancel (this.symm.trans ((Units.ext (congrFun e₂ φ)).trans (one_mul _).symm))) rfl)
  have r2 : ∀ w, (evI w r : Fv L w) * ev w y.2.val = ev w x.2.val * completionTransportEquiv g.toRingEquiv w (ev _ y.2.val) := fun w =>
    (map_mul (ev w) _ _).symm.trans ((congrArg (fun z : IdeleGroup₃ L => ev w z.2.val) (inv_mul_cancel_right _ y)).trans
      (map_mul (ev w) _ _))
  have := fin_prod χ ∅ r fun w _ => by
    have q := r2 w
    rw [hy, hy] at q
    by_cases h : w ∈ S
    · rw [if_pos h, if_pos ((sS w).2 h), ← ev_finiteAdeleTransport, ← map_mul, e₁, mul_left_eq_self₀] at q
      rw [show evI w r = 1 from Units.ext (q.resolve_right (n₁ ⟨w, h⟩)), map_one]
    · rw [if_neg h, if_neg (mt (sS w).1 h), map_one, mul_one, mul_one] at q
      have : w ∉ T := fun m => h (mem_biUnion.2 ⟨_, mem_image_of_mem _ m, mem_placesOver_iff₃.2 rfl⟩)
      simp only [T, mem_union, not_or, Set.Finite.mem_toFinset, Set.mem_compl_iff, not_not] at this
      refine this.2 _ (q ▸ ?_)
      exact (SymplecticTransfer.norm_of_val w (k := 0) ((mem_completionUnits_iff_valued.1 (h₁ w this.1)).trans (by simp))).trans (by simp)
  rw [← r1, prod_empty] at this
  simpa [r, inv] using (show χ.χ r = 1 from this)
end LocalCoefficients.Lift
end
end
section
open NumberField Matrix Filter Topology
open scoped ContDiff
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.BaseChangeRankOne
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.ShintaniLocalBaseChange
open SymplecticTransfer (rt)
variable {K : Type} [Field K] [NumberField K] {χ : Hecke K}
theorem chR_normSq_eq_chC (e u) (z : ℂˣ) : chR e u (Complex.normSq z) = chC 0 u z := by
  have p : 0 < Complex.normSq z := Complex.normSq_pos.2 z.ne_zero
  rw [chR, chC, sign_pos p, abs_of_pos p, Complex.normSq_eq_norm_sq, Complex.cpow_def_of_ne_zero (by simp),
    Complex.cpow_def_of_ne_zero (by simp), ← Complex.ofReal_log (by positivity),
    ← Complex.ofReal_log (by positivity), Real.log_pow]
  simp; congr 1; ring
theorem heckeCharCompNorm_complex_component₂ {k k' : CharactersWithLocalConditions.Fld} [NumberField k] [NumberField k'] (h : k ≤ k') (χ : Hecke k) (w z) :
    (heckeCharCompNorm h χ).co w z = χ.χ (iE (w.1.embedding.comp (incl h)) z) := by
  let _ := (incl h).toAlgebra
  rw [co_eq, ← embeddingCases_complex (fun w => iR w (Units.map Complex.normSq.toMonoidHom z)) (fun w => iC w z) (fun w => iC w (uC z))]
  exact congrArg χ.χ (relativeIdeleNorm_embeddingInclusion _ z)
end LocalCoefficients.BaseChangeRankOne
end
end
