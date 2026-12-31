import ArtinConjecture.AllFieldsProofs.PadicGroups.SchwartzFunctions.LimitLemma
import ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedEigensystems.WeightedDefs
set_option autoImplicit false
open scoped Pointwise NumberField
noncomputable section
namespace ArtinAllFieldsProofs.P3_11

variable {G Γ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group Γ]
  {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

variable (M) in
def SchwartzModule.sub (N T₀ : Subgroup G) (lam : T₀ →* Rˣ) : Submodule R (G → M) where
  carrier := {f | Lim.IsSch N T₀ lam f}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ => (smul_zero _).symm, IsLocallyConstant.const 0,
    ⟨∅, isCompact_empty, fun _ h => absurd rfl h⟩⟩
  add_mem' {f g} hf hg := by
    obtain ⟨hf1, hf2, hf3, C, hC, hCf⟩ := hf
    obtain ⟨hg1, hg2, hg3, C', hC', hCg⟩ := hg
    refine ⟨fun x n hn => ?_, fun x τ => ?_, hf3.add hg3, C ∪ C', hC.union hC', fun x hx => ?_⟩
    · simp only [Pi.add_apply, hf1 x n hn, hg1 x n hn]
    · simp only [Pi.add_apply, hf2 x τ, hg2 x τ, smul_add]
    · by_cases h : f x = 0
      · have hgx : g x ≠ 0 := fun h' => hx (by simp [h, h'])
        exact Set.mul_subset_mul_right Set.subset_union_right (hCg x hgx)
      · exact Set.mul_subset_mul_right Set.subset_union_left (hCf x h)
  smul_mem' c f hf := by
    obtain ⟨hf1, hf2, hf3, C, hC, hCf⟩ := hf
    refine ⟨fun x n hn => ?_, fun x τ => ?_, hf3.comp (c • ·), C, hC, fun x hx => ?_⟩
    · simp only [Pi.smul_apply, hf1 x n hn]
    · simp only [Pi.smul_apply, hf2 x τ]; exact smul_comm _ _ _
    · exact hCf x fun h => hx (by simp [h])

theorem SchwartzModule.stable (N T₀ : Subgroup G) (lam : T₀ →* Rˣ) (ι : Γ →* G) (γ : Γ) :
    ∀ f ∈ SchwartzModule.sub M N T₀ lam, LinearMap.funLeft R M (fun x => (ι γ)⁻¹ * x) f ∈ SchwartzModule.sub M N T₀ lam := by
  rintro f ⟨hf1, hf2, hf3, C, hC, hCf⟩
  refine ⟨fun x n hn => ?_, fun x τ => ?_, hf3.comp_continuous (continuous_const.mul continuous_id),
    (fun y => ι γ * y) '' C, hC.image (continuous_const.mul continuous_id), fun x hx => ?_⟩
  · simp only [LinearMap.funLeft_apply, ← mul_assoc]; exact hf1 _ n hn
  · simp only [LinearMap.funLeft_apply, ← mul_assoc]; exact hf2 _ τ
  · obtain ⟨c, hc, n, hn, hcn⟩ := Set.mem_mul.1 (hCf _ hx)
    refine Set.mem_mul.2 ⟨ι γ * c, Set.mem_image_of_mem _ hc, n, hn, ?_⟩
    rw [mul_assoc, hcn, mul_inv_cancel_left]

variable (M) in
def SchwartzModule.rho (N T₀ : Subgroup G) (lam : T₀ →* Rˣ) (ι : Γ →* G) : Representation R Γ (SchwartzModule.sub M N T₀ lam) where
  toFun γ := (LinearMap.funLeft R M (fun x => (ι γ)⁻¹ * x)).restrict (SchwartzModule.stable N T₀ lam ι γ)
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun x => by
    simp [LinearMap.restrict_apply, LinearMap.funLeft_apply])
  map_mul' a b := LinearMap.ext fun f => Subtype.ext (funext fun x => by
    simp [LinearMap.restrict_apply, LinearMap.funLeft_apply, mul_assoc])

end ArtinAllFieldsProofs.P3_11
