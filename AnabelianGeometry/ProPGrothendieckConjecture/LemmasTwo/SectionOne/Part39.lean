import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Defs
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part34
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.GroupGenus
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.OpenSubgroupFixedField.Main
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.MatrixLogarithm.SubfieldBasis
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.BadPlacesOverConstants
import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Lifting

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.CuspidalExtension ProPGrothendieck.AbsoluteGenusZero Module AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField ProPGrothendieck.SurfaceActionLimitTower Filter Topology
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
variable {p : ℕ} [hp : Fact p.Prime]
def rationalFormCombination {V G : Type} (φ : V → G → ℚ_[p]) : (V →₀ ℂ_[p]) →ₗ[ℂ_[p]] G → ℂ_[p] := Finsupp.linearCombination _ fun v x => algebraMap _ _ (φ v x)
theorem exists_bijective_h1_pullback {G Q : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [Group Q] [TopologicalSpace Q] [T2Space Q] (h : G →* Q) (hc : Continuous h) (hs : Function.Surjective h) {N : Subgroup G} (hk : h.ker = N) :
    ∃ β : H1 p (∅ : Set Q) →ₗ[ℚ_[p]] H1 p (N : Set G), Function.Bijective β ∧ ∀ l x, (β l).1 x = l.1 (h x) := by
  let β : H1 p (∅ : Set Q) →ₗ[ℚ_[p]] H1 p (N : Set G) := (LinearMap.funLeft _ _ h).restrict fun l o => h1_mem.2 ⟨(h1_mem.1 o).1.comp hc, fun x y => (congrArg l (map_mul h x y)).trans ((h1_mem.1 o).2.1 _ _),
    fun x m => (congrArg l (hk.ge m)).trans (by simpa using (h1_mem.1 o).2.1 1 1)⟩
  have bs : Function.Surjective β := fun l => by
    obtain ⟨a, b, c⟩ := h1_mem.1 l.2
    let m := h.liftOfSurjective hs ⟨.mk' (fun x => Multiplicative.ofAdd (l.1 x)) b, fun x o => c x (hk.le o)⟩
    have e : (fun x => (m x).toAdd) ∘ h = l.1 := funext fun x => congrArg Multiplicative.toAdd (h.liftOfRightInverse_comp_apply _ _ _ x)
    exact ⟨⟨fun x => (m x).toAdd, h1_mem.2 ⟨(hc.isClosedMap.isQuotientMap hc hs).continuous_iff.2 (e ▸ a), map_mul m, fun _ o => o.elim⟩⟩, Subtype.ext e⟩
  exact ⟨β, ⟨fun l m e => Subtype.ext (hs.injective_comp_right (congrArg Subtype.val e)), bs⟩, fun _ _ => rfl⟩
theorem exists_curve_group_presentation {k Ω F : Type} [Field k] [CharZero k] [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω] [Field F] [Algebra k F] [IsAlgClosed F] {M : IntermediateField k F} {C} (θ : Ω →ₐ[k] F) (cv : Cv M C) (na : ¬ commutator (Ge M) ≤ MaxProPUnramifiedKernel M C p) :
    ∃ (Q E : Type) (_ : Group Q) (_ : TopologicalSpace Q) (_ : Pf Q) (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E) (j : Q →* E) (π : E →* (Ω ≃ₐ[k] Ω)) (h : Ge M →* Q) (i : (F ≃ₐ[M] F) →* E) (𝓘 : _), Continuous j ∧ Function.Injective j ∧
      Continuous π ∧ Function.Surjective π ∧ π.ker = j.range ∧ IsHyperbolicCurveProGroup p {p} 𝓘 M C h ∧ Continuous i ∧ Function.Surjective i ∧ (∀ s, j (h s) = i s.1) ∧ ∀ s y, θ (π (i s) y) = s (θ y) := by
  classical
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed k
  have := cv.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero M
  have := compactSpace_Ge M
  have := normal_map_Nu M C p
  choose r hr using fun s : F ≃ₐ[M] F => f0_res (K := k) θ.toRingHom s.toRingEquiv fun a => (congrArg s (θ.commutes a)).trans ((s.commutes (algebraMap k M a)).trans (θ.commutes a).symm)
  replace hr : ∀ s y, θ (r s y) = s (θ y) := hr
  let π₀ : (F ≃ₐ[M] F) →* (Ω ≃ₐ[k] Ω) := .mk' r fun a b => AlgEquiv.ext fun y => θ.injective (by simp [hr])
  have c₀ : Continuous π₀ := continuous_of_continuousAt_one _ fun W o => ((mem_nhds_one_galois_iff_exists_finset W).1 (map_one π₀ ▸ o)).elim fun S w => (mem_nhds_one_galois_iff_exists_finset _).2 ⟨S.image θ, fun s u => w _ fun y m => θ.injective ((hr s y).trans (u _ (Finset.mem_image_of_mem θ m)))⟩
  obtain ⟨ε, hε⟩ := SurfaceActionWeightCriterion.exists_algEquiv_algebraicClosure_eq_algHom θ
  have s₀ : Function.Surjective π₀ := fun σ => by
    have : IsAlgClosed (algebraicClosure k F) := IsAlgClosure.isAlgClosed k
    have : CharZero (algebraicClosure k F) := charZero_of_injective_algebraMap (algebraMap k _).injective
    exact ((restrictionToConstantsOpenSurjective_holds k F M C cv).2.2.2.1 (ε.autCongr σ)).imp fun s u => AlgEquiv.ext fun y => θ.injective ((hr s y).trans (by simpa [hε] using u (ε y)))
  have k₀ : ∀ s, π₀ s = 1 ↔ s ∈ Ge M := fun s => ⟨fun o => (mem_Ge_iff_fixes_algebraic M s).2 fun x a => (ε.surjective ⟨x, mem_algebraicClosure_iff.2 a⟩).elim fun y e => by
    rw [← show θ y = x from (hε y).symm.trans (congrArg _ e), ← hr]; exact congrArg θ (DFunLike.congr_fun o y), fun o => AlgEquiv.ext fun y => θ.injective ((hr s y).trans ((mem_Ge_iff_fixes_algebraic M s).1 o _ ((Algebra.IsAlgebraic.isAlgebraic y).algHom θ)))⟩
  let N := (MaxProPUnramifiedKernel M C p).map (Ge M).subtype
  have : IsClosed (N : Set (F ≃ₐ[M] F)) := (IsClosed.isCompact (by rw [MaxProPUnramifiedKernel, Subgroup.coe_sInf]; exact isClosed_biInter fun V o => V.isClosed_of_isOpen o.2.1)).image continuous_subtype_val |>.isClosed
  let π := QuotientGroup.lift N π₀ fun s o => (k₀ s).2 (Subgroup.map_subtype_le _ o)
  have cπ : Continuous π := (QuotientGroup.isQuotientMap_mk N).continuous_iff.2 c₀
  let h : Ge M →* π.ker := ((QuotientGroup.mk' N).comp (Ge M).subtype).codRestrict _ fun s => (k₀ s).2 s.2
  have hc : Continuous h := (QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _
  have hs : Function.Surjective h := fun ⟨e, o⟩ => (QuotientGroup.mk_surjective e).elim fun s w => ⟨⟨s, (k₀ s).1 (by subst w; exact o)⟩, Subtype.ext w⟩
  have hk : h.ker = MaxProPUnramifiedKernel M C p := Subgroup.ext fun s => Subtype.ext_iff.trans ((QuotientGroup.eq_one_iff _).trans (Subgroup.mem_map_iff_mem Subtype.val_injective))
  obtain ⟨_, _, -⟩ := compact_totallyDisconnected_proP_of_qt M (C := C) (p := p) ⟨hc, hs, hk.ge, hk ▸ ‹_›⟩
  have := SurfaceActionWeightCriterion.totallyDisconnectedSpace_of_extension π.ker.subtype π continuous_subtype_val Subtype.val_injective cπ π.ker.range_subtype.symm
  have : Pf π.ker := {}
  have : Pf ((F ≃ₐ[M] F) ⧸ N) := {}
  exact ⟨π.ker, _, _, _, ‹_›, _, _, ‹_›, π.ker.subtype, π, h, QuotientGroup.mk' N, _, continuous_subtype_val, Subtype.val_injective, cπ, fun σ => (s₀ σ).elim fun s e => ⟨s, e⟩, π.ker.range_subtype.symm,
    ⟨cv, hc, hs, hk.trans (proSigmaKernel_singleton_eq_maxProPUnramifiedKernel M C hp.1).symm, by_contra fun o => na (Subgroup.commutator_le.2 fun x _ y _ => proSigmaKernel_singleton_eq_maxProPUnramifiedKernel M C hp.1 ▸ by_contra fun w => o ⟨x, y, w⟩), rfl⟩, QuotientGroup.continuous_mk, QuotientGroup.mk_surjective, fun _ => rfl, hr⟩
end ProPGrothendieck.MotivicMarkedExtensions
