import Functoriality.SmallRank.GaloisRepresentations.Automorphy.LocalGlobalCompatibility
import Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.CentralCharacter
import Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
import Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Functoriality.SmallRank.GaloisRepresentations.Basics.BrauerNesbitt
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.GaussIntegral
import Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.TypeAndThorneRelation
import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {m l : ℕ} [Fact l.Prime]
section
variable {F : Type} [Field F] [NumberField F]
def Hecke.mul (a b : Hecke F) : Hecke F := ⟨a.χ * b.χ, a.cont.mul b.cont, fun x => by simp [a.triv, b.triv]⟩
def Hecke.pow (a : Hecke F) (n : ℤ) : Hecke F := ⟨a.χ ^ n, a.cont.zpow n, fun x => by simp [a.triv]⟩
theorem cc_dual {π : Cusp F (Fin m)} {ω} (h : π.IsCC ω) : π.dual.IsCC (ω.pow (-1)) := fun φ hφ z g => by
  rw [π.dual_val] at hφ
  obtain ⟨ψ, hψ, rfl⟩ := hφ
  simp [LinearMap.funLeft_apply, adelicOuterInvolution_mul, adelicOuterInvolution_adelicScalar, h ψ hψ, Hecke.pow]
theorem cc_tw {π : Cusp F (Fin m)} {ω} (h : π.IsCC ω) (η : Hecke F) : (π.tw η).IsCC (ω.mul (η.pow m)) :=
  fun φ hφ z g => by
  rw [π.tw_val] at hφ
  obtain ⟨ψ, hψ, rfl⟩ := hφ
  simp [mulFn, adelicDet_mul, adelicDet_adelicScalar, h ψ hψ, Hecke.pow, Hecke.mul]; ring
end
theorem weakBaseChange_of_strongBaseChange {k k' : Fld} {fd fd'} (h : k ≤ k') {π π'}
    (s : @IsStrongBaseChange k k' { to_finiteDimensional := fd } { to_finiteDimensional := fd' } m h π π') :
    WBC (n := m) ⟨k, fd, π⟩ ⟨k', fd', π'⟩ := ⟨h, ∅, fun P hP _ => s.1 P hP⟩
theorem sq_eq_one_iff_of_ne_zero_unit {u : ℂˣ} (h : u ^ 2 = 1) : u = 1 ∨ u = -1 := by
  have : (u : ℂ) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, h, Units.val_one]
  exact (sq_eq_one_iff.1 this).imp (fun h => Units.ext h) fun h => Units.ext h
theorem exists_complexConj_of_embedding (j : Qb →+* ℂ) : ∃ c : G, ∀ z, j (c z) = (starRingEnd ℂ) (j z) := by
  let _ := j.toAlgebra
  let c : ℂ ≃ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ
  exact ⟨c.restrictNormal Qb, fun z => AlgEquiv.restrictNormal_commutes c Qb z⟩
variable (K : GaloisRepresentationFacts)
include K
theorem residueCard_eq_pow_residueDegree₂ (W : WeilDeligneTheory.T.Weil) {k k' : Fld} (fd : FiniteDimensional ℚ k) (fd' : FiniteDimensional ℚ k')
    (h : k ≤ k') {P : Ideal Zb} (hP : P.IsMaximal) : GaloisComparison.qq k' P = GaloisComparison.qq k P ^ relativeResidueDegree₂ k k' P := by
  obtain ⟨-, f, -, e, -⟩ := W.sub (ptP k fd P hP) (ptP k' fd' P hP) ⟨h, rfl⟩
  have e' : GaloisComparison.qq k' P = GaloisComparison.qq k P ^ f := e
  rw [relativeResidueDegree₂, e', Nat.log_pow (show 1 < GaloisComparison.qq k P from (W.phi (ptP k fd P hP)).2.2.1)]
variable (A : T.ArtinFiniteOrderGaloisToHeckeCharacter) (C : T.CycOf)
include A C
variable (G' : ArthurClozelCyclicBaseChange)
include G'
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World WeilDeligneTheory SymmetricPowerDeduction.Loc
theorem aut_ext_aux (A M N : Type) [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A] [Field M] [Field N]
    [IsAlgClosed M] [IsAlgClosed N] [CharZero M] [CharZero N] [Algebra A M] [Algebra A N] (e₀ : M ≃+* N) :
    ∃ σ : M ≃+* N, ∀ a, σ (algebraMap A M a) = algebraMap A N a := by
  obtain ⟨s, hv⟩ := exists_isTranscendenceBasis ℚ M
  have hw := (AlgEquiv.ofRingEquiv (R := ℚ) (f := e₀) (by simp)).isTranscendenceBasis hv
  rw [Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ A] at hv hw
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hv
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hw
  let e := hv.1.aevalEquiv.symm.trans hw.1.aevalEquiv
  refine ⟨IsAlgClosure.equivOfEquiv M N e.toRingEquiv, fun a => ?_⟩
  have := IsAlgClosure.equivOfEquiv_algebraMap M N e.toRingEquiv (algebraMap A _ a)
  rw [← IsScalarTower.algebraMap_apply] at this
  rw [this]
  exact congrArg Subtype.val (e.commutes a)
theorem aut_ext {A : Type} [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A] (i j : A →+* ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ a, σ (i a) = j a :=
  @aut_ext_aux A ℂ ℂ _ _ _ _ _ _ _ _ _ i.toAlgebra j.toAlgebra (RingEquiv.refl ℂ)
variable {m : ℕ} (K : GaloisRepresentationFacts) (P : GalP) (D : T.WeilDeligneFacts) (B : Bas)
include K P D B
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {m l : ℕ} [Fact l.Prime]
theorem exists_enum {α : Type} (φ : Multiset α) : ∃ f : Fin φ.card → α, φ = Finset.univ.val.map f := by
  refine ⟨fun i => ((Fintype.equivFinOfCardEq (Multiset.card_coe φ)).symm i).1, ?_⟩
  conv_lhs => rw [← Multiset.map_univ_coe φ, ← Multiset.map_univ_val_equiv
    (Fintype.equivFinOfCardEq (Multiset.card_coe φ)).symm, Multiset.map_map]
  rfl
theorem exists_unramified_character_of_unramified {x : Pt} {a : BoundedIrreducibleWeilCharacter x.k x.P} (W : WeilDeligneTheory.T.Weil) (h : IsUnramifiedIrreducible a) : ∃ c : x.W →* ℂ, a.1 = subgroupExtendByZero₃ c ∧
    ∀ g : x.W, (g : G) ∈ LocalInertiaGroup x.k x.P → c g = 1 := by
  obtain ⟨n, ρ, -, -, -, e⟩ := a.2
  have : n = 1 := by
    have := h 1 (one_mem _)
    rw [e, ch, subgroupExtendByZero₃, dif_pos (one_mem _)] at this
    simpa [show (⟨1, one_mem _⟩ : WW x.k x.P) = 1 from rfl] using this
  subst this
  have e' : a.1 = subgroupExtendByZero₃ (Matrix.detMonoidHom.comp ρ) := by
    rw [e, ch]; congr 1; funext g; simp [Matrix.trace, Matrix.det_unique]
  exact ⟨_, e', fun g hg => by have := h g hg; rwa [e', subgroupExtendByZero₃, dif_pos g.2] at this⟩
theorem prod_sat (W : WeilDeligneTheory.T.Weil) (H : LocalLanglandsGL) (x : Pt) {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin m) x.v)} (g : ρ.Good) {ω}
    (c : IsLocalCentralCharacter ρ ω) (u : Unr (rec' x _ ρ)) :
    (sat (rec' x _ ρ)).prod = ω (weilReciprocityMap x ⟨_, (W.phi x).1⟩) := by
  obtain ⟨n, f, hf⟩ : ∃ (n : ℕ) (f : Fin n → _), rec' x _ ρ = Finset.univ.val.map f := ⟨_, exists_enum _⟩
  have u' : ∀ i, (f i).1.2 = 0 ∧ IsUnramifiedIrreducible (f i).1.1 := fun i => u (f i) (by rw [hf]; simp)
  choose a ha hb using fun i => exists_unramified_character_of_unramified W (u' i).2
  have q0 : (x.q : ℂ) ≠ 0 := by have := (W.phi x).2.2.1; exact_mod_cast (by omega : x.q ≠ 0)
  have d1 : deg x.k x.P 1 = 0 := ((W.ker x 1 (one_mem _)).1).2 (one_mem _)
  let σ : x.W →* Mat _ ℂ :=
    { toFun := fun w => diagonal fun i => a i w * nrm x.k x.P (f i).2 w
      map_one' := by simp [nrm, d1]
      map_mul' := fun v w => by
        rw [diagonal_mul_diagonal]; congr 1; funext i
        simp only [nrm, map_mul, Subgroup.coe_mul, W.mul x _ v.2 _ w.2, Int.cast_add, add_mul, Complex.cpow_add _ _ q0]
        ring }
  have := ((Classical.epsilon_spec H).1 x).cc _ ρ ω _ σ g c ⟨⊥, inferInstance, fun w hw _ => by
    simp [σ, hb _ w hw, nrm, ((W.ker x w w.2).1).2 hw]⟩ (by
      funext w
      rw [show Classical.epsilon IsRecs x _ ρ = _ from hf]
      rw [chP, Multiset.map_map, ← Finset.sum_eq_multiset_sum, Finset.sum_apply]
      by_cases h : w ∈ x.W <;> simp [ch, subgroupExtendByZero₃, h, σ, Matrix.trace, seg, (u' _).1, ha])
    ⟨_, (W.phi x).1⟩
  rw [← this, hf]
  rw [sat, Multiset.map_map, ← Finset.prod_eq_multiset_prod]
  simp [σ, locOf, ha, subgroupExtendByZero₃, nrm, (W.phi x).2.1]
  exact Finset.prod_congr rfl fun i _ => congrArg (· * _)
    ((congrFun (ha i) _).trans (dif_pos (W.phi x).1))
section
variable {F : Type} [Field F] [NumberField F]
theorem fin_order (ω : Hecke F) (h : ∀ a, ω.χ (a, 1) = 1) : ∃ n : ℕ, 0 < n ∧ ∀ x, ω.χ x ^ n = 1 := by
  have c : Continuous fun y : IntegralFiniteAdeleUnits F => (ω.χ (1, y.1) : ℂ) := Units.continuous_val.comp (ω.cont.comp (by fun_prop))
  have : CompactSpace (IntegralFiniteAdeleUnits F) := isCompact_iff_compactSpace.1 isCompact_UO
  have td : TotallyDisconnectedSpace (FiniteAdeles₄ F) := ⟨fun s _ hs a ha b hb => ext_ev fun v =>
    (hs.image _ (ev_cont v).continuousOn).subsingleton ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩⟩
  have : TotallyDisconnectedSpace (FiniteAdeles₄ F)ˣ := ⟨fun s _ hs a ha b hb => Units.ext
    ((hs.image _ Units.continuous_val.continuousOn).subsingleton ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)⟩
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (G := IntegralFiniteAdeleUnits F) (U := {y | ‖(ω.χ (1, y.1) : ℂ) - 1‖ < 1})
    (isOpen_lt (c.sub continuous_const).norm continuous_const) (by simp [show ((1, 1) : IdeleGroup₃ F) = 1 from rfl])
  have k1 : ∀ y ∈ U, ω.χ (1, y.1) = 1 := fun y hy => Units.ext (AdelicSymplecticBasics.no_small (ω.unit (by
      simp [abI, mem_integralFiniteAdeleUnits_iff.1 y.2])) fun k => by
    have := hU (pow_mem hy k)
    rwa [Set.mem_ofPred_eq, SubmonoidClass.coe_pow, show ((1, y.1 ^ k) : IdeleGroup₃ F) = (1, y.1) ^ k by simp, map_pow,
      Units.val_pow_eq_pow_val] at this)
  have op : IsOpen (ω.χ.ker : Set (IdeleGroup₃ F)) := by
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (mem_of_superset ((isOpen_univ.prod
      (isOpen_integralFiniteAdeleUnits.isOpenMap_subtype_val _ U.isOpen)).mem_nhds ⟨trivial, 1, one_mem U, rfl⟩) ?_)
    rintro ⟨a, _⟩ ⟨-, y, hy, rfl⟩
    show ω.χ _ = 1
    rw [show ((a, y.1) : IdeleGroup₃ F) = (a, 1) * (1, y.1) by simp, map_mul, h, k1 y hy, one_mul]
  obtain ⟨C, hC, hx⟩ := idele_cpt (K := F)
  have lc : IsLocallyConstant ω.χ := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    filter_upwards [(op.preimage (continuous_const_mul x⁻¹)).mem_nhds (by simp)] with y hy
    have : ω.χ (x⁻¹ * y) = 1 := hy
    rw [map_mul, map_inv, inv_mul_eq_one] at this; exact this.symm
  have fin : (ω.χ.range : Set ℂˣ).Finite := by
    have : CompactSpace C := isCompact_iff_compactSpace.1 hC
    refine ((lc.comp_continuous (continuous_subtype_val (p := (· ∈ C)))).range_finite).subset ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨q, t, e⟩ := hx x
    exact ⟨⟨_, e⟩, by simp [ω.triv, show ω.χ (aI t) = 1 from h _]⟩
  have : Finite ω.χ.range := fin
  exact ⟨Nat.card ω.χ.range, Nat.card_pos, fun x =>
    congrArg Subtype.val (pow_card_eq_one' (x := (⟨_, x, rfl⟩ : ω.χ.range)))⟩
theorem dual_tw (π : Cusp F (Fin m)) (η : Hecke F) : (π.tw η).dual = π.dual.tw (η.pow (-1)) := Subtype.ext (by
  rw [Cusp.dual_val, Cusp.tw_val, Cusp.tw_val, Cusp.dual_val, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1; ext f g; simp [mulFn, LinearMap.funLeft_apply, adelicDet_adelicOuterInvolution, Hecke.pow])
end
variable (K : GaloisRepresentationFacts)
include K
theorem wt_sym {F : Type} [Field F] [NumberField F] [IsCMField F] {π : Cusp F (Fin m)} (h : π.IsRegularAlgebraicConjSelfDual) {a}
    (w : π.Wt a) (τ : F →+* ℂ) (i) :
    a (τ.comp (IsCMField.complexConj F).toRingEquiv.symm.toRingHom) i = -a τ i.rev := by
  have h1 : (π.cj (IsCMField.complexConj F).toRingEquiv).Wt _ := weight_of_embeddingParam_eq K
    (fun τ => τ.comp (IsCMField.complexConj F).toRingEquiv.symm.toRingHom) (fun τ => by
      rw [← ((K.wtOps F m π).1 _).2.2.2.2.2 (IsCMField.complexConj F).toRingEquiv]
      congr 2; ext; simp) w
  rw [h.2] at h1
  exact congrFun (congrFun ((K.wtOps F m _).2.1 _ _ h1 ((K.wtOps F m π).2.2.1 a w)) τ) i
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {m l : ℕ} [Fact l.Prime]
theorem sat_shift {L : SymmetricPowerDeduction.Loc} (hq : 0 < L.q) (c : ℝ) (φ : L.Par) :
    sat (shift c φ) = (sat φ).map (· * (L.q : ℂ) ^ (-(c : ℂ))) := by
  simp only [sat, shift, Multiset.map_map, Function.comp]
  refine Multiset.map_congr rfl fun a _ => ?_
  rw [mul_assoc, ← Complex.cpow_add _ _ (by exact_mod_cast hq.ne')]; push_cast; ring_nf
theorem sat_shift' (W : WeilDeligneTheory.T.Weil) {x : Pt} (c : ℝ) (φ : Par x) :
    sat (shift c φ) = (sat φ).map (· * (GaloisComparison.qq x.k x.P : ℂ) ^ (-(c : ℂ))) :=
  sat_shift (L := locOf x) (by have := (W.phi x).2.2.1; exact Nat.cast_pos.2 (by omega : 0 < x.q)) c φ
theorem sum_neg_weight_add_rho_eq_zero {a : Fin m → ℤ} (h : ∑ i, a i = 0) :
    (Finset.univ.val.map fun i => -((a i : ℂ) + rhoB m i)).sum = 0 := by
  rw [← Finset.sum_eq_multiset_sum, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Int.cast_sum, h]
  have := Finset.sum_range_id_mul_two m
  simp only [rhoB, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun i => i) m]
  rcases m with _ | m
  · simp
  · have : ((∑ i ∈ Finset.range (m + 1), i : ℕ) : ℂ) * 2 = (m + 1) * m := by exact_mod_cast this
    simp only [nsmul_eq_mul]; push_cast at *; linear_combination this / 2
variable (K : GaloisRepresentationFacts) (P : GalP) (B : Bas)
include K B
include P
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World WeilDeligneTheory SymmetricPowerDeduction.Loc
structure Ctx : Prop where
  K : GaloisRepresentationFacts
  P : GalP
  D : T.WeilDeligneFacts
  Q : PadicHodgeFacts
  B : Bas
  W : WeilGroupTheorems
  G : GlobalGLTheorems
  art : T.ArtinFiniteOrderGaloisToHeckeCharacter
  cyc : T.CycOf
  dr : LocalLiftingRing.LiftingRingHypotheses phD
  l41 : LocalLiftingRing.T.LatticesConnectOverExtension phD
  cheb : WeilDeligneTheory.Cheb
  chr : WeilDeligneTheory.T.ChrFin 1
variable {m l : ℕ} [Fact l.Prime]
def twF {k : Fld} (ι : Ql l ≃+* ℂ) (R : Rep m (Ql l)) (χ : Gal k →* ℂˣ) : Rep m (Ql l) := fun g =>
  toGL (ι.symm (subgroupExtendByZero₃ (fun g => (χ g : ℂ)) g) • (R g).val)
theorem characterTwist_val {k : Fld} (ι : Ql l ≃+* ℂ) (R : Rep m (Ql l)) (χ : Gal k →* ℂˣ) {g} (hg : g ∈ Gal k) :
    (twF ι R χ g).val = ι.symm (χ ⟨g, hg⟩) • (R g).val := by
  rw [twF, subgroupExtendByZero₃, dif_pos hg]
  refine toGL_val ?_
  rw [Algebra.smul_def]
  exact (((χ _).isUnit.map ι.symm).map _).mul (R g).isUnit
theorem ae_Ine_le_gal {N : Fld} (fN : FiniteDimensional ℚ N) : ForAlmostAllPrimes₂ fun P => Ine P ≤ Gal N := by
  obtain ⟨n, hn⟩ := ram_bound fN
  refine ⟨Finset.range (n + 1), fun R hR o => ?_⟩
  obtain ⟨p, hp, hpR⟩ := exists_prime_under R
  refine hn p hp ?_ R hR hpR
  by_contra h
  exact o p (by simp; omega) hp hpR
theorem characterTwist_spec {k N : Fld} (fN : FiniteDimensional ℚ N) (ι : Ql l ≃+* ℂ) {R : Rep m (Ql l)}
    {χ : Gal k →* ℂˣ} (hχ : ∀ g : Gal k, (g : G) ∈ Gal N → χ g = 1) (hR : IsRepQ (Gal k) R) :
    IsRepQ (Gal k) (twF ι R χ) ∧ (IsSemisimpleOn₂ (Gal k) R → IsSemisimpleOn₂ (Gal k) (twF ι R χ)) ∧
    (Irr (Gal k) R → Irr (Gal k) (twF ι R χ)) ∧ ∀ t t', HasFr k ι R t →
      ForAlmostAllPrimes₂ (fun P => ∀ φ : Gal k, IsFrob k P φ → t' P = (t P).map (· * (χ φ⁻¹ : ℂ))) → HasFr k ι (twF ι R χ) t' := by
  have st : ∀ V : Submodule (Ql l) (Fin m → Ql l), (∀ g ∈ Gal k, ∀ v ∈ V, (twF ι R χ g).val *ᵥ v ∈ V) ↔
      ∀ g ∈ Gal k, ∀ v ∈ V, (R g).val *ᵥ v ∈ V := fun V => forall₂_congr fun g hg => forall₂_congr fun v _ => by
    rw [characterTwist_val _ _ _ hg, Matrix.smul_mulVec, V.smul_mem_iff (by simp)]
  refine ⟨⟨fun a ha b hb => Units.ext ?_, ?_⟩, fun h V hV => ?_, fun h V hV => h V ((st V).1 hV),
    fun t t' h e => ?_⟩
  · rw [Units.val_mul, characterTwist_val _ _ _ ha, characterTwist_val _ _ _ hb, characterTwist_val _ _ _ (mul_mem ha hb), hR.1 a ha b hb,
      show (⟨a * b, mul_mem ha hb⟩ : Gal k) = ⟨a, ha⟩ * ⟨b, hb⟩ from rfl, map_mul, Units.val_mul, map_mul,
      Units.val_mul, smul_mul_smul_comm]
  · rw [continuousOn_iff_continuous_restrict]
    have lc : IsLocallyConstant χ := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
      filter_upwards [((isOpen_Gal N).preimage (continuous_subtype_val.comp (continuous_const_mul x⁻¹))).mem_nhds
        (by simp)] with y hy
      have := hχ (x⁻¹ * y) hy
      rw [map_mul, map_inv, inv_mul_eq_one] at this; exact this.symm
    refine ((lc.comp fun u => ι.symm u).continuous.smul (continuousOn_iff_continuous_restrict.1 hR.2)).congr
      fun g => (characterTwist_val _ _ _ g.2).symm
  · obtain ⟨V', a, b⟩ := h V ((st V).1 hV)
    exact ⟨V', (st V').2 a, b⟩
  · refine ForAlmostAllPrimes₂.mono ((ForAlmostAllPrimes₂.and h e).and (ae_Ine_le_gal fN)) fun P _ h => ⟨fun g hg => Units.ext ?_, fun φ hφ => ?_⟩
    · rw [characterTwist_val _ _ _ hg.2, h.1.1.1 g hg, hχ _ (h.2 hg.1)]; simp
    · rw [characterTwist_val _ _ _ (inv_mem hφ.1), h.1.2 ⟨φ, hφ.1⟩ hφ, ← Matrix.charpoly_map]
      have := GaloisRepresentationBasics.charpoly_smul₂ (A := (R φ⁻¹).val.map ι.toRingHom) (M := t P)
        (by rw [Matrix.charpoly_map]; exact h.1.1.2 φ hφ) (χ (⟨φ, hφ.1⟩ : Gal k)⁻¹)
      refine Eq.trans (congrArg _ ?_) this
      ext i j; simp
      exact .inl (by rw [← Units.val_inv_eq_inv_val, ← map_inv]; rfl)
variable (X : Ctx)
include X
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
open SymmetricPowerDeduction (TotallyRealSubfield PrimeWithPadicComplexIso MatrixGaloisRep GG TotallyRealFieldFinitePlace TotallyRealFieldInfinitePlace Dv)
variable {ι : PrimeWithPadicComplexIso} {K : TotallyRealSubfield} {n : ℕ}
theorem ofGaloisRep_val_of_mem (r : MatrixGaloisRep ι K) {g : G} (hg : g ∈ Gal K.K) : (ofG r g).val = r.ρ ⟨g, hg⟩ := by
  have e : subgroupExtendByZero₃ (H := GG K) (fun h => r.ρ h) g = r.ρ ⟨g, hg⟩ := dif_pos hg
  rw [ofG, e]
  exact toGL_val ((Group.isUnit _).map r.ρ)
theorem ofGaloisRep_val (r : MatrixGaloisRep ι K) (g : GG K) : (ofG r g).val = r.ρ g := ofGaloisRep_val_of_mem r g.2
theorem exists_toGaloisRep_eq (ι : PrimeWithPadicComplexIso) {R : Rep n (Ql ι.l)} (h : IsHom (Gal K.K) R) :
    ∃ a : GG K →* Matrix (Fin n) (Fin n) ι.k, toG ι R = ⟨n, a⟩ ∧ ∀ g, a g = (R g).val :=
  ⟨_, dif_pos h, fun _ => rfl⟩
theorem gIso_symm {r r' : MatrixGaloisRep ι K} (h : r.Iso r') : r'.Iso r := by
  obtain ⟨A, B, h1, h2, h3⟩ := h
  refine ⟨B, A, h2, h1, fun g => ?_⟩
  calc r'.ρ g * B = B * (A * r'.ρ g) * B := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
    _ = _ := by rw [← h3, Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one]
theorem gIso_n {r r' : MatrixGaloisRep ι K} (h : r.Iso r') : r.n = r'.n := by
  obtain ⟨A, B, h1, h2, -⟩ := h
  have := Matrix.trace_mul_comm A B
  rw [h1, h2] at this
  simpa using this
theorem iso_mk {a b : GG K →* Matrix (Fin n) (Fin n) ι.k} {R R' : Rep n (Ql ι.l)}
    (ha : ∀ g, a g = (R g).val) (hb : ∀ g, b g = (R' g).val) :
    MatrixGaloisRep.Iso ⟨n, a⟩ ⟨n, b⟩ ↔ Iso (Gal K.K) R R' := by
  refine ⟨fun ⟨A, B, h1, h2, h3⟩ => ⟨⟨B, A, h2, h1⟩, fun g hg => Units.ext ?_⟩,
    fun ⟨X, h⟩ => ⟨X⁻¹.val, X.val, X.inv_mul, X.mul_inv, fun g => ?_⟩⟩
  · show _ = B * _ * A
    rw [← ha ⟨g, hg⟩, ← hb ⟨g, hg⟩, Matrix.mul_assoc, h3, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  · show a g * _ = _ * b g
    rw [ha, hb, h g g.2, ← Units.val_mul, ← Units.val_mul]; congr 1; group
theorem iso_ofGaloisRep_of_iso_toGaloisRep {r : MatrixGaloisRep ι K} {R : Rep n (Ql ι.l)} (h : IsHom (Gal K.K) R) (i : r.Iso (toG ι R)) :
    ∃ a, r = ⟨n, a⟩ ∧ Iso (Gal K.K) (ofG ⟨n, a⟩) R := by
  obtain ⟨b, e, hb⟩ := exists_toGaloisRep_eq ι h
  rw [e] at i
  obtain ⟨m, a⟩ := r
  obtain rfl : m = n := gIso_n i
  exact ⟨a, rfl, (iso_mk (fun g => (ofGaloisRep_val ⟨m, a⟩ g).symm) hb).1 i⟩
theorem iso_toGaloisRep_of_iso_ofGaloisRep {r : MatrixGaloisRep ι K} {R : Rep r.n (Ql ι.l)} (h : IsHom (Gal K.K) R)
    (i : Iso (Gal K.K) (ofG r) R) : r.Iso (toG ι R) := by
  obtain ⟨b, e, hb⟩ := exists_toGaloisRep_eq ι h
  rw [e]
  exact (iso_mk (fun g => (ofGaloisRep_val r g).symm) hb).2 i
theorem irr_iso {l : ℕ} [Fact l.Prime] {H : Subgroup G} {R R' : Rep n (Ql l)} (i : Iso H R R') (h : Irr H R) :
    Irr H R' := by
  obtain ⟨X, hX⟩ := i
  intro V hV
  let e : (Fin n → Ql l) ≃ₗ[Ql l] (Fin n → Ql l) := Matrix.toLin'OfInv X.inv_mul X.mul_inv
  have := h (V.comap X.val.mulVecLin) fun g hg v hv => by
    have := hV g hg _ hv
    rw [hX g hg] at this
    simpa [Matrix.mulVec_mulVec, Matrix.mul_assoc] using this
  have s : Function.Surjective X.val.mulVecLin := fun v => ⟨X⁻¹.val *ᵥ v, by simp [Matrix.mulVec_mulVec]⟩
  rw [← Submodule.map_comap_eq_of_surjective s V]
  rcases this with h | h <;> rw [h]
  · simp
  · exact .inr (by rw [Submodule.map_top, LinearMap.range_eq_top.2 s])
theorem complexConj_mem_gal_and_sq {k : Fld} (t : IsTotallyReal k) {c : G} (h : IsCx c) : c ∈ Gal k ∧ c * c = 1 := by
  obtain ⟨φ, h⟩ := h
  refine ⟨fun x => φ.injective ?_, AlgEquiv.ext fun x => φ.injective ?_⟩
  · exact (h x).trans (RingHom.congr_fun
      (IsTotallyReal.complexEmbedding_isReal (φ.comp (algebraMap k Qb))) x)
  · simp [h]
theorem IsGal.ne' {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {r : Rep n (Ol l)} (x : Pt) {π : Cusp x.k (Fin n)}
    (h : IsGal ⟨x.k, x.fd, π⟩ l ι r) : ((l : Zb) ∉ x.P →
      wdPar x ι (fun g => (gen r g).val) = rec' x _ ((π.loc x.v).tw ((1 - (n : ℂ)) / 2))) ∧
    ∃ w : ℤ, (l : Zb) ∉ x.P → ∀ a ∈ rec' x _ ((π.loc x.v).tw ((1 - (n : ℂ)) / 2)), a.2 = -(w : ℝ) / 2 := by
  obtain ⟨k, fd, ⟨v, a, b⟩, P, hP, o⟩ := x
  obtain rfl : P.under _ = v := o
  exact ⟨h.ne P hP, h.pure.imp fun _ h => h P hP⟩
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
open SymmetricPowerDeduction (TotallyRealSubfield PrimeWithPadicComplexIso MatrixGaloisRep GG TotallyRealFieldFinitePlace TotallyRealFieldInfinitePlace Dv)
variable {ι : PrimeWithPadicComplexIso} {K : TotallyRealSubfield} {n : ℕ}
section
variable {F : Type} [Field F] [NumberField F] (π : Cusp F (Fin n))
theorem twAbs_add (z z' : ℂ) : (π.twAbs z).twAbs z' = π.twAbs (z + z') := Subtype.ext (by
  rw [Cusp.twAbs_val, Cusp.twAbs_val, Cusp.twAbs_val, ← Submodule.map_comp]
  congr 1; ext f g; simp [mulFn, Complex.cpow_add _ _ (idelicNorm_ne_zero _)]; ring)
theorem twAbs_zero : π.twAbs 0 = π := Subtype.ext (by
  rw [Cusp.twAbs_val]
  conv_rhs => rw [← Submodule.map_id π.1]
  congr 1; ext f g; simp [mulFn])
theorem twAbs_dual (z : ℂ) : (π.twAbs z).dual = π.dual.twAbs (-z) := Subtype.ext (by
  rw [Cusp.dual_val, Cusp.twAbs_val, Cusp.twAbs_val, Cusp.dual_val, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1; ext f g
  simp only [mulFn, LinearMap.funLeft_apply, adelicDet_adelicOuterInvolution, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  rw [Complex.cpow_neg]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← abI_mul_cpow, inv_mul_cancel, ideleNorm_one₂]; simp)
theorem sd_tw (c : ℂ) : (π.twAbs c).dual.twAbs (c + c) = π.twAbs c ↔ π.dual = π := by
  rw [twAbs_dual, twAbs_add, neg_add_cancel_left]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  simpa [twAbs_add, twAbs_zero] using congrArg (·.twAbs (-c)) h
theorem sd_unit (h : π.dual = π) : π.Unitary := by
  obtain ⟨s, hs⟩ := π.2.1
  have := π.cen_unique hs (h ▸ π.cen_dual hs)
  exact ⟨s, by have := congrArg Complex.re this; simp at this; linarith, hs⟩
theorem inf_tw (X : GaloisRepresentationFacts) (z : ℂ) (τ) : (π.twAbs z).inf τ = (π.inf τ).map (· + z) := by
  rw [((X.wtOps F n _).1 τ).1, ((X.wtOps F n π).1 τ).1, ((X.wtOps F n π).1 τ).2.2.2.2.1]
  simp only [pz, Multiset.map_map, Function.comp]
  exact Multiset.map_congr rfl fun _ _ => by ring
theorem regularAlgebraic_halfTwist_iff (X : GaloisRepresentationFacts) : (π.twAbs (((n : ℂ) - 1) / 2)).IsRegularAlgebraic ↔
    ∀ τ, ∃ M : Multiset ℤ, M.Nodup ∧ π.inf τ = M.map (↑) := by
  rw [(X.wtOps F n _).2.2.2.1]
  refine forall_congr' fun τ => exists_congr fun M => and_congr_right fun _ => ?_
  rw [inf_tw _ X, ← (Multiset.map_injective (add_left_injective (((n : ℂ) - 1) / 2))).eq_iff (a := π.inf τ),
    Multiset.map_map]
  rfl
end
theorem pset_toRealWeilRep_eq_pz_resRC (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) : DirichletSeriesPositivity.holomorphicExponents (SymmetricPowerDeduction.toRealWeilRep φ) = pz (restrictRealParameterToComplex φ) := by
  induction φ using Multiset.induction_on with
  | empty => rfl
  | cons a s ih =>
    obtain ⟨c | c, x⟩ := a <;>
    simp only [DirichletSeriesPositivity.holomorphicExponents, SymmetricPowerDeduction.toRealWeilRep, pz, restrictRealParameterToComplex, Multiset.cons_bind, Multiset.map_add, Multiset.filterMap_cons] at ih ⊢ <;>
    rw [← ih] <;> simp
    rw [Multiset.cons_swap, neg_div, ← sub_eq_add_neg]
theorem ps_eq (τ : UC K.K) (φ : K.K →+* ℂ) :
    SymmetricPowerDeduction.AutomorphicData.realPlaceExponents (W0.par τ) (InfinitePlace.mk φ) = τ.1.2.inf φ := by
  rw [Cusp.inf, dif_pos (K.tr.isReal _), ← pset_toRealWeilRep_eq_pz_resRC]
  exact congrArg (fun x => DirichletSeriesPositivity.holomorphicExponents (SymmetricPowerDeduction.toRealWeilRep x)) (Multiset.map_id' _)
theorem ps_eq' (τ : UC K.K) (v : TotallyRealFieldInfinitePlace K) : SymmetricPowerDeduction.AutomorphicData.realPlaceExponents (W0.par τ) v = τ.1.2.inf v.embedding := by
  rw [← ps_eq, InfinitePlace.mk_embedding]
abbrev detHalfTwist (K : TotallyRealSubfield) (π : Cusp K.K (Fin n)) : FC n := ⟨K.K, K.fd, π.twAbs (((n : ℂ) - 1) / 2)⟩
theorem world_regularAlgebraic_iff (X : GaloisRepresentationFacts) (τ : UC K.K) : SymmetricPowerDeduction.AutomorphicData.IsRegularAlgebraicOddRank (W := W0) τ ↔ (detHalfTwist K τ.1.2).π.IsRegularAlgebraic := by
  rw [regularAlgebraic_halfTwist_iff _ X]
  exact ⟨fun h φ => ps_eq τ φ ▸ h _, fun h v => (ps_eq' τ v).symm ▸ h _⟩
theorem world_selfDual_iff (τ : UC K.K) : SymmetricPowerDeduction.AutomorphicData.SD (W := W0) τ ↔ τ.1.2.dual = τ.1.2 := by
  obtain ⟨⟨n, π⟩, h⟩ := τ
  have u : 0 < n ∧ π.dual.Unitary := ⟨h.1, h.2.elim fun s h => ⟨-s, by simp [h.1], π.cen_dual h.2⟩⟩
  refine (Eq.congr_left (show UC.or ⟨⟨n, π⟩, h⟩ π.dual = ⟨⟨n, π.dual⟩, u⟩ from dif_pos u)).trans ?_
  exact ⟨fun e => eq_of_heq (Sigma.mk.inj (congrArg Subtype.val e)).2, fun e => Subtype.ext (congrArg (Sigma.mk n) e)⟩
theorem regularAlgebraicEssSelfDual_detHalfTwist_iff (π : Cusp K.K (Fin n)) : (detHalfTwist K π).RegularAlgebraicEssSelfDual ((n : ℤ) - 1) ↔ (detHalfTwist K π).π.IsRegularAlgebraic ∧ π.dual = π := by
  rw [FC.RegularAlgebraicEssSelfDual, and_iff_right K.tr, ← sd_tw π (((n : ℂ) - 1) / 2)]
  simp
theorem regularAlgebraicEssSelfDual_of_regularAlgebraic (X : GaloisRepresentationFacts) {τ : UC K.K} (ra : SymmetricPowerDeduction.AutomorphicData.IsRegularAlgebraicOddRank (W := W0) τ) (sd : SymmetricPowerDeduction.AutomorphicData.SD (W := W0) τ) :
    (detHalfTwist K τ.1.2).RegularAlgebraicEssSelfDual ((τ.1.1 : ℤ) - 1) := (regularAlgebraicEssSelfDual_detHalfTwist_iff _).2 ⟨(world_regularAlgebraic_iff X τ).1 ra, (world_selfDual_iff τ).1 sd⟩
theorem aut_iff (X : GaloisRepresentationFacts) (P : GalP) (r : MatrixGaloisRep ι K) (hn : Odd r.n) :
    SymmetricPowerDeduction.AutomorphicData.Aut (W := W0) r ↔ IsAutomorphicTotallyReal K.K ((r.n : ℤ) - 1) ι.e (ofG r) := by
  refine ⟨fun ⟨τ, _, ra, sd, i⟩ => ?_, fun ⟨π, hk, p, i⟩ => ?_⟩
  · have p := regularAlgebraicEssSelfDual_of_regularAlgebraic X ra sd
    have g := isGal P τ.2.1 (.inr ⟨_, p⟩) ι.l ι.e
    obtain ⟨a, rfl, h⟩ := iso_ofGaloisRep_of_iso_toGaloisRep (isRep_genericFibre g.rep).1 (gIso_symm i)
    exact ⟨_, rfl, p, h⟩
  · obtain ⟨k, fd, π⟩ := π
    obtain rfl : k = K.K := hk
    obtain ⟨π, rfl⟩ : ∃ π' : Cusp K.K (Fin r.n), π = π'.twAbs (((r.n : ℂ) - 1) / 2) :=
      ⟨π.twAbs (-(((r.n : ℂ) - 1) / 2)), by rw [twAbs_add, neg_add_cancel, twAbs_zero]⟩
    have g := isGal P hn.pos (.inr ⟨_, p⟩) ι.l ι.e
    obtain ⟨ra, sd⟩ := (regularAlgebraicEssSelfDual_detHalfTwist_iff π).1 p
    let τ : UC K.K := ⟨⟨_, π⟩, hn.pos, sd_unit π sd⟩
    exact ⟨τ, hn, (world_regularAlgebraic_iff X τ).2 ra, (world_selfDual_iff τ).2 sd, gIso_symm (iso_toGaloisRep_of_iso_ofGaloisRep (isRep_genericFibre g.rep).1 i)⟩
end AutomorphicRepresentationsGL
end
end
