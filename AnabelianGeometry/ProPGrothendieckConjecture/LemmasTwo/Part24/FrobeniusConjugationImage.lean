import AnabelianGeometry.Foundations.Curves.FrobeniusEigenvalueBound.Main
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Statements
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FrobeniusLifts.FrobeniusLift.PowerMap
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FrobeniusLifts.Main
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.FrobeniusLiftMain

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.X
open IntermediateField ProPGrothendieck.MeasureValuedCocycles Polynomial ProPGrothendieck.IR ProPGrothendieck.IR.SingleIrreducibleLayer Multiplicative
open ProPGrothendieck.MarkedExtensions₂ (FrobeniusGroupData₂ IsFrobeniusOffSet)
open ProPGrothendieck.MarkedExtensions₂.B (kf_gal mem_fixingSubgroup_isOfFinOrder_iff commutator_mem_fixingSubgroup_isOfFinOrder isClosed_fixingSubgroup_isOfFinOrder cy_eq_of_map_isOfFinOrder_eq_pow)
open ProPGrothendieck.MarkedExtensions₂.M (IsInertiaMap gaussPoints_holds gaussPoint_valuation_algebraMap_lt_one_iff)
open ProPGrothendieck.SurfaceActionWeightCriterion (LiesOverGaussPoint)
section
variable {p : ℕ} [Fact p.Prime] {B : Type} [Group B] [TopologicalSpace B] (q : ℕ) (a : (B →ₜ* Multiplicative (PadicAlgCl p)) × PadicAlgCl p)
def pwR (y z : B) : Prop := (a.1 y).toAdd = a.2 * (a.1 z).toAdd
variable (p) in
def eigenvalueNormBound₃ (Γ : Subgroup B) : Prop := ∀ y ∈ Γ, a.1 y ≠ 1 → ∀ ι : PadicAlgCl p →+* ℂ, ‖ι a.2‖ ^ 2 * q ≤ 1
end
theorem rootsOfUnity_eq_of_valuation_sub_lt_one {k Γ : Type} [Field k] [LinearOrderedCommGroupWithZero Γ] (v : Valuation k Γ) {N : ℕ} (n : v N = 1) {a b : k} (x : a ^ N = 1) (y : b ^ N = 1) (h : v (a - b) < 1) : a = b := by_contra fun o => by
  have N0 : N ≠ 0 := fun e => by simp [e] at n
  have u : ∀ {a : k}, a ^ N = 1 → v a = 1 := fun e => (pow_eq_one_iff_left N0).1 (by rw [← map_pow, e, map_one])
  have b0 : b ≠ 0 := fun e => by simpa [e] using u y
  refine n.not_lt (lt_of_eq_of_lt (congrArg v (show _ = ∑ i ∈ Finset.range N, (1 - (a / b) ^ i) by rw [Finset.sum_sub_distrib, geom_sum_eq (mt (div_eq_one_iff_eq b0).1 o), div_pow, x, y]; simp)) (v.map_sum_lt one_ne_zero fun i _ => ?_))
  rw [← mul_neg_geom_sum, map_mul, one_sub_div b0, map_div₀, u y, div_one, v.map_sub_swap]
  exact mul_lt_one_of_lt_of_le h (v.map_sum_le fun j _ => by simp [u x, u y])
open PadicSections PadicSections.G.HE PadicSections.G PadicSections.G.FrobeniusEigenvalueBound in
theorem eigenvalueNormBound_range_of_unramified (p : ℕ) [Fact p.Prime] (k K Ω B : Type) [Field k] [Finite k] [Field K] [Algebra k K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Group B] [TopologicalSpace B] (S : Set (ValuationSubring K))
    (ρ : fixingSubgroup (Ω ≃ₐ[K] Ω) {y : Ω | IsOfFinOrder y} →ₜ* B) (φ : Ω ≃ₐ[K] Ω) (a) (pk : (p : k) ≠ 0) (fg : (⊤ : IntermediateField k K).FG) (td : Algebra.trdeg k K = 1) (sf : S.Finite) (hφ : ∀ y, IsOfFinOrder y → φ y = y ^ Nat.card k)
    (ur : ∀ g, IsFrobeniusOffSet S g.1 1 → ρ g = 1) (h : ∀ g g', g'.1 * φ = φ * g.1 → pwR a (ρ g) (ρ g')) : eigenvalueNormBound₃ p (Nat.card k) a ρ.toMonoidHom.range := by
  rintro _ ⟨y, rfl⟩ n ι
  let ℓ := ringChar k
  have hℓ : Fact ℓ.Prime := ⟨CharP.char_is_prime k _⟩
  have : CharP K ℓ := charP_of_injective_algebraMap (algebraMap k K).injective ℓ
  have : CharP (Cl K) ℓ := charP_of_injective_algebraMap (algebraMap K (Cl K)).injective ℓ
  have pℓ : p ≠ ℓ := fun e => pk (e ▸ CharP.cast_eq_zero k ℓ)
  obtain ⟨d, hd⟩ : ∃ d : ℕ+, Nat.card k = ℓ ^ (d : ℕ) := by
    have := Fintype.ofFinite k
    rw [Nat.card_eq_fintype_card]; exact (FiniteField.card k ℓ).imp fun _ h => h.2
  obtain ⟨L, hL, hKL, gen, hF⟩ := exists_geometric_field hℓ.out fg td
  let := SubfieldInclusionAlgebra hL
  have : ExpChar K ℓ := .prime hℓ.out
  have : Algebra.IsAlgebraic K Ω := IsAlgClosure.isAlgebraic
  have := (kf_gal (K := K) (Ω := Ω) ℓ).1
  have : CompactSpace (fixingSubgroup (Ω ≃ₐ[K] Ω) {y : Ω | IsOfFinOrder y}) := isCompact_iff_compactSpace.1 isClosed_fixingSubgroup_isOfFinOrder.isCompact
  rw [hd]
  exact norm_sq_mul_card_le_one (fun _ => rfl) hL hKL gen hF weilKillsTorsion_holds pℓ (tameInertia_of_isFunField hℓ.out hL hKL hF Fact.out pℓ) sf φ d.2 (hd ▸ hφ)
    (a.1.toMonoidHom.comp ρ.toMonoidHom) (a.1.continuous.comp ρ.continuous) a.2 (fun g i => (congrArg a.1 (ur g i)).trans (map_one a.1)) h y n ι
theorem eigenvalueNormBound_range_of_frobenius_conj (p : ℕ) [Fact p.Prime] (k Ω B D : Type) [Field k] [Finite k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] [Group B] [TopologicalSpace B] [Pf B] [Group D] [TopologicalSpace D] [Pf D]
    (t w : Ω) (E : Finset Ω) (r : D →* RingAut Ω) (ρ : D →ₜ* B) (φ : RingAut Ω) (a) (p0 : (p : k) ≠ 0) (ht : Transcendental k t) (al : Algebra.IsAlgebraic k⟮t⟯ Ω)
    (rc : ∀ y, {d | r d y = y} ∈ nhds (1 : D)) (ri : ∀ g : RingAut Ω, (∃ d, r d = g) ↔ g t = t ∧ g w = w ∧ ∀ y, IsOfFinOrder y → g y = y)
    (ie : ∀ d (A : ValuationSubring Ω), (E : Set Ω) ⊆ A → IsInertiaMap A (r d) → ρ d = 1) (f1 : φ t = t) (f2 : φ w = w) (f3 : ∀ y, IsOfFinOrder y → φ y = y ^ Nat.card k)
    (co : ∀ d, ∃ d', (∀ y, r d' (φ y) = φ (r d y)) ∧ pwR a (ρ d) (ρ d')) : eigenvalueNormBound₃ p (Nat.card k) a ρ.toMonoidHom.range := by
  have : IsAlgClosure k⟮t⟯ Ω := ⟨inferInstance, al⟩
  obtain ⟨F, _, _, _, _, _, hU, fin⟩ := MarkedExtensions₂.B.exists_field_of_open_subgroup₂ (MulAction.stabilizer (Ω ≃ₐ[k⟮t⟯] Ω) w) (stabilizer_isOpen_of_isIntegral w)
  let _ : Algebra k F := ((algebraMap k⟮t⟯ F).comp (algebraMap k k⟮t⟯)).toAlgebra
  have : IsScalarTower k k⟮t⟯ F := .of_algebraMap_eq fun _ => rfl
  have : Algebra.EssFiniteType k k⟮t⟯ := essFiniteType_iff.2 (fg_adjoin_of_finite (Set.finite_singleton t))
  have : Algebra.EssFiniteType k F := .comp k k⟮t⟯ F
  have : IsAlgClosure F Ω := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k⟮t⟯) F⟩
  have mk : ∀ g : RingAut Ω, g t = t → g w = w → (∀ c, g (algebraMap k Ω c) = algebraMap k Ω c) → ∀ x, g (algebraMap F Ω x) = algebraMap F Ω x := fun g u v c =>
    (hU (AlgEquiv.ofRingEquiv (f := g) fun y => rc_eq (g : Ω →+* Ω) c (S := {t}) (fun _ (e : _ = t) => e ▸ u) y y.2)).1 v
  have h := fun d => (ri _).1 ⟨d, rfl⟩
  let r1 : D →* Ω ≃ₐ[F] Ω := .mk' (fun d => .ofRingEquiv (f := r d) (mk _ (h d).1 (h d).2.1 fun c => (rc_fin _ c).elim (fun e => by rw [e, map_zero]) ((h d).2.2 _)))
    fun a b => AlgEquiv.ext fun y => by simp
  let G := _root_.fixingSubgroup (Ω ≃ₐ[F] Ω) {y : Ω | IsOfFinOrder y}
  let r2 : D →* G := r1.codRestrict G fun d => (_root_.mem_fixingSubgroup_iff _).2 (h d).2.2
  have c2 : Continuous r2 := (MarkedExtensions₂.M.continuous_of_stabilizer_mem_nhds_one r1 rc).subtype_mk _
  have s2 : Function.Surjective r2 := fun g => by
    obtain ⟨d, e⟩ := (ri g.1.toRingEquiv).2 ⟨(g.1.restrictScalars k⟮t⟯).commutes (AdjoinSimple.gen k t), (hU (g.1.restrictScalars _)).2 g.1.commutes, (_root_.mem_fixingSubgroup_iff _).1 g.2⟩
    exact ⟨d, Subtype.ext (AlgEquiv.ext fun y => DFunLike.congr_fun e y)⟩
  obtain ⟨χ, e⟩ : ∃ χ : G →* B, ∀ d, χ (r2 d) = ρ d := ⟨_, r2.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv s2) ⟨ρ.toMonoidHom, fun d m =>
    ie d ⊤ (fun _ _ => trivial) fun y _ => by rw [show r d y = y from DFunLike.congr_fun (congrArg Subtype.val m) y]; simp⟩⟩
  have top : k⟮AdjoinSimple.gen k t⟯ = ⊤ := lift_injective _ (by rw [lift_adjoin_simple, lift_top]; rfl)
  have t1 : Transcendental k (AdjoinSimple.gen k t) := fun h => ht (isAlgebraic_iff.1 h)
  have t0 : Transcendental k (AdjoinSimple.gen k t)⁻¹ := fun h => t1 (IsAlgebraic.inv_iff.1 h)
  have fS : (⋃ y ∈ E, ⋃ a ∈ (minpoly k⟮t⟯ y).coeffs, {V : ValuationSubring k⟮t⟯ | a ∉ V}).Finite := E.finite_toSet.biUnion fun y _ => (Finset.finite_toSet _).biUnion fun a _ => ((finite_valuationSubring_mem_not_mem t1 top a).union (finite_valuationSubring_mem_not_mem t0 (top_le_iff.1 (top.ge.trans
      (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self _ _))))) a)).subset fun V u => (V.mem_or_inv_mem _).imp (⟨·, u⟩) (⟨·, u⟩)
  have := eigenvalueNormBound_range_of_unramified p k F Ω B {W | W.comap (algebraMap k⟮t⟯ F) ∈ ⋃ y ∈ E, ⋃ a ∈ (minpoly k⟮t⟯ y).coeffs, {V : ValuationSubring k⟮t⟯ | a ∉ V}} ⟨χ, (c2.isClosedMap.isQuotientMap c2 s2).continuous_iff.2 (ρ.continuous.congr fun s => (e s).symm)⟩
    (.ofRingEquiv (f := φ) (mk φ f1 f2 fun c => (rc_fin _ c).elim (fun e => by rw [e, map_zero]) fun e => by
      have := Fintype.ofFinite k
      rw [f3 _ e, ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card])) a p0 (fg_top _ _)
    (((MarkedExtensions₂.trdeg_eq_of_isAlgebraic_tower k k⟮t⟯ F).1 inferInstance).symm.trans (((MarkedExtensions₂.trdeg_eq_of_isAlgebraic_tower k k⟮t⟯ Ω).1 al).trans (by simpa using (isTranscendenceBasis_single_of_isAlgebraic ht al).cardinalMk_eq_trdeg.symm)))
    ((fS.biUnion fun A _ => fin A).subset fun W m => Set.mem_biUnion m rfl) f3 (s2.forall.2 fun d ⟨A, _, u, v⟩ => (e d).trans (ie d A (fun y m => ?_) fun y m => by have := v y m; rwa [pow_one] at this))
    (s2.forall.2 fun d g u => ?_)
  · convert this using 1
    exact Subgroup.ext fun b => ⟨fun ⟨d, u⟩ => ⟨r2 d, (e d).trans u⟩, fun ⟨g, u⟩ => (s2 g).elim fun d v => ⟨d, (e d).symm.trans (v ▸ u)⟩⟩
  · simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_not] at u
    exact rc_min (K := k⟮t⟯) A (al.1 y).isIntegral fun a n => IsScalarTower.algebraMap_apply k⟮t⟯ F Ω a ▸ u y m a n
  · obtain ⟨d', v, b⟩ := co d
    obtain rfl : g = r2 d' := Subtype.ext (AlgEquiv.ext (φ.surjective.forall.2 fun y => (DFunLike.congr_fun u y).trans (v y).symm))
    exact (congrArg₂ (pwR a) (e d) (e d')).mpr b
end ProPGrothendieck.MotivicMarkedExtensions.X
