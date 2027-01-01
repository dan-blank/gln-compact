import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.HyperbolicMarkedExtension
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.MovingCuspExistence
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FrobeniusGroupData
import AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.CharacterExtension
import AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.AlgebraicSubextensionFinite
import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.ValuationSubringExtension

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open IntermediateField Filter
theorem exists_field_of_open_subgroup₂ {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (U : Subgroup (Ω ≃ₐ[K] Ω)) (o : IsOpen (U : Set (Ω ≃ₐ[K] Ω))) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (_ : Algebra F Ω) (_ : IsScalarTower K F Ω), FiniteDimensional K F ∧ (∀ s, s ∈ U ↔ ∀ x, s (algebraMap F Ω x) = algebraMap F Ω x) ∧
      ∀ A : ValuationSubring K, {W : ValuationSubring F | W.comap (algebraMap K F) = A}.Finite := by
  obtain ⟨E, fE, hE⟩ := (krullTopology_mem_nhds_one_iff K Ω U).1 (o.mem_nhds U.one_mem)
  let L := separableClosure K Ω
  obtain ⟨q, _⟩ := ExpChar.exists L
  have : ExpChar Ω q := expChar_of_injective_algebraMap (algebraMap L Ω).injective q
  let b := Module.finBasis K E
  choose n y hy using fun i => IsPurelyInseparable.pow_mem L q (b i : Ω)
  let r := AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) L
  have rc : ∀ s (x : L), (r s x : Ω) = s x := fun s x => s.restrictNormal_commutes L x
  have u : ∀ s, (∀ i, r s (y i) = y i) → s ∈ U := fun s h => hE ((mem_fixingSubgroup_iff _ _).2 fun x m => by
    have e : s.toLinearMap ∘ₗ E.val.toLinearMap = E.val.toLinearMap := b.ext fun i => (iterateFrobenius Ω q (n i)).injective (by
      show s (b i) ^ q ^ n i = b i ^ q ^ n i
      rw [← map_pow, ← hy]
      exact (rc s _).symm.trans (congrArg _ (h i)))
    exact LinearMap.congr_fun e ⟨x, m⟩)
  have oH : IsOpen (U.map r : Set (L ≃ₐ[K] L)) := Subgroup.isOpen_of_mem_nhds _ (g := 1) ((eventually_all.2 fun i => RestrictedRamification.eventually_algEquiv_apply_eq₃ 1 (y i)).mono fun g h => by
    obtain ⟨s, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := L) (F := K) Ω g
    exact ⟨s, u s h, rfl⟩)
  have e : (fixedField (U.map r)).fixingSubgroup = U.map r := InfiniteGalois.fixingSubgroup_fixedField ⟨_, Subgroup.isClosed_of_isOpen _ oH⟩
  refine ⟨fixedField (U.map r), inferInstance, inferInstance, inferInstance, inferInstance, (InfiniteGalois.isOpen_iff_finite _).1 (e.symm ▸ oH), fun s => ⟨fun m x => ?_, fun h => ?_⟩, fun A => ?_⟩
  · exact (rc s x).symm.trans (congrArg _ (x.2 ⟨_, s, m, rfl⟩))
  · obtain ⟨t, m, w⟩ := e.le ((mem_fixingSubgroup_iff _ (r s)).2 fun x m => Subtype.ext ((rc s x).trans (h ⟨x, m⟩)))
    exact (U.mul_mem_cancel_left (inv_mem m)).1 (u _ fun i => by rw [map_mul, map_inv, w, inv_mul_cancel]; rfl)
  have := (U.map r).quotient_finite_of_isOpen oH
  obtain ⟨O, rfl⟩ := AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois.exists_valuationSubring_comap_algebraMap_eq₄ (KK := L) A
  refine (Set.finite_range fun g : _ ⧸ U.map r => (O.comap (g.out : L →+* L)).comap (algebraMap _ L)).subset fun W m => ?_
  obtain ⟨V, rfl⟩ := AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois.exists_valuationSubring_comap_algebraMap_eq₄ (KK := L) W
  obtain ⟨g, e⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := K) V O m
  obtain ⟨s, v⟩ := QuotientGroup.mk_out_eq_mul (U.map r) g
  refine ⟨g, ValuationSubring.ext _ _ fun x => .trans (iff_of_eq (congrArg (· ∈ O) ?_)) (e x)⟩
  exact (DFunLike.congr_fun v x.1).trans (congrArg g (x.2 s))
end ProPGrothendieck.MarkedExtensions₂.B
