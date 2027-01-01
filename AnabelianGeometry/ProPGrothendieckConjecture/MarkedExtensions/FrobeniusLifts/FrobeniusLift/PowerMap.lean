import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.HyperbolicMarkedExtension
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.MovingCuspExistence
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FrobeniusGroupData

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Filter Topology Polynomial IntermediateField
theorem kf_cont {G F L : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Field F] [Field L] [Algebra F L] (φ : G →* (L ≃ₐ[F] L)) (h : ∀ z, IsOpen {g | φ g z = z}) : Continuous φ := by
  refine continuous_of_continuousAt_one φ fun U hU => ?_
  rw [map_one] at hU
  obtain ⟨N, _, s⟩ := (krullTopology_mem_nhds_one_iff F L U).1 hU
  let b := Module.finBasis F N
  have : ∀ᶠ g in 𝓝 1, ∀ i, φ g (b i) = b i := eventually_all.2 fun i => (h _).mem_nhds (by simp)
  refine mem_map.2 (this.mono fun g a => s ((mem_fixingSubgroup_iff _ _).2 fun y hy => ?_))
  exact LinearMap.congr_fun (b.ext a : (φ g).toLinearMap ∘ₗ N.val.toLinearMap = N.val.toLinearMap) ⟨y, hy⟩
variable {K Ω : Type} [Field K] [Field Ω]
theorem kf_cm (A : ValuationSubring Ω) (f : K →+* Ω) (x : K) : (A.comap f).valuation x < 1 ↔ A.valuation (f x) < 1 := by
  simp only [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_comap, map_inv₀, map_eq_zero]
variable [Algebra K Ω]
variable [IsAlgClosure K Ω]
theorem kf_gal (p : ℕ) [ExpChar K p] : CompactSpace (Ω ≃ₐ[K] Ω) ∧ ∀ y : Ω, (∀ g : Ω ≃ₐ[K] Ω, g y = y) → ∃ n c, algebraMap K Ω c = y ^ p ^ n := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have := expChar_of_injective_algebraMap (algebraMap K Ω).injective p
  let F := perfectClosure K Ω
  have : IsAlgClosure F Ω := ⟨‹_›, inferInstance⟩
  have : IsGalois F Ω := ⟨⟩
  refine ⟨Function.Surjective.compactSpace (f := F.fixingSubgroup.subtype.comp F.fixingSubgroupEquiv.symm.toMonoidHom) (kf_cont _ fun z => by exact stabilizer_isOpen_of_isIntegral (K := F) z)
    fun g => ⟨F.fixingSubgroupEquiv ⟨g, fun z => ?_⟩, by ext; rfl⟩, fun y h => (mem_perfectClosure_iff_pow_mem p).1 ?_⟩
  · obtain ⟨n, c, e⟩ := (mem_perfectClosure_iff_pow_mem p).1 z.2
    refine (iterateFrobenius Ω p n).injective (show g z ^ p ^ n = z.1 ^ p ^ n from ?_)
    rw [← map_pow, ← e, g.commutes]
  · obtain ⟨z, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) y).2 fun g => h (g.restrictScalars K)
    exact z.2
end ProPGrothendieck.MarkedExtensions₂.B
