import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SectionConsequences.Independence
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CappedGroupWeights.CuspClassCount

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.RatioFieldCharacters
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.InertiaProjectiveLifting.SectionConsequences
noncomputable section
variable {p : ℕ} [Fact p.Prime] {H0 H3 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]

theorem eig_of_conj_section {ρ : H0 →* MulAut F} {ρ' : H3 →* MulAut F} {U : Subgroup F} {H K : Subgroup (padicInertiaSubgroup p)}
    (hKH : K ≤ H) (hK0 : K ≤ H0)
    (h : ∀ (τ : H3) (σ : H0), (τ : padicInertiaSubgroup p) = σ → (τ : padicInertiaSubgroup p) ∈ K →
      (∃ u ∈ U, ∀ y, ρ' τ y = u * ρ σ y * u⁻¹) ∧ ∀ y ∈ U, ρ σ y ∈ U)
    {k : ℤ} {ψ : U → ℂ_[p]} (he : isCyclotomicEigenHom p ρ U H k ψ) : isCyclotomicEigenHom p ρ' U K k ψ := by
  refine ⟨he.1, fun τ hτ y hy' => ?_⟩
  obtain ⟨⟨u, hu, e⟩, hk⟩ := h τ ⟨τ, hK0 hτ⟩ rfl hτ
  have hy := hk y y.2
  have e1 : (⟨ρ' τ (y : F), hy'⟩ : U) = ⟨u, hu⟩ * ⟨ρ ⟨τ, hK0 hτ⟩ (y : F), hy⟩ * (⟨u, hu⟩ : U)⁻¹ :=
    Subtype.ext (e y)
  rw [e1, additive_padicComplex_conj_eq p U ψ he.1.2, he.2 ⟨τ, hK0 hτ⟩ (hKH hτ) y hy]

theorem conj_mem_iff_of_mem₂ {U : Subgroup F} {u : F} (hu : u ∈ U) (y : F) : u * y * u⁻¹ ∈ U ↔ y ∈ U := by
  rw [U.mul_mem_cancel_right (U.inv_mem hu), U.mul_mem_cancel_left hu]

variable [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem ratioField_key {ρ : H0 →* MulAut F} {ρ' : H3 →* MulAut F} (hle : H3 ≤ H0) (ho : IsOpen (H3 : Set (padicInertiaSubgroup p)))
    (hA : isJointlyContinuousAction p H0 F ρ) (hA' : isJointlyContinuousAction p H3 F ρ') (hG : openSubgroupHomologyHodgeTate p H0 F ρ)
    (hc : ∀ (τ : H3) (σ : H0), (τ : padicInertiaSubgroup p) = σ → ∃ u : F, ∀ y, ρ' τ y = u * ρ σ y * u⁻¹)
    {U : Subgroup F} (hU : IsOpen (U : Set F)) :
    ∃ K : Subgroup (padicInertiaSubgroup p), IsOpen (K : Set (padicInertiaSubgroup p)) ∧ K ≤ H3 ∧
      ∀ (τ : H3) (σ : H0), (τ : padicInertiaSubgroup p) = σ → (τ : padicInertiaSubgroup p) ∈ K →
        (∃ u ∈ U, ∀ y, ρ' τ y = u * ρ σ y * u⁻¹) ∧ ∀ y, ρ σ y ∈ U ↔ y ∈ U := by
  have hi : Continuous (Subgroup.inclusion hle) := continuous_subtype_val.subtype_mk _
  obtain ⟨K, hK, h⟩ := CurveSurfaceGroup.w86_Inn H3 F (ρ.comp (Subgroup.inclusion hle)) ρ' U
    (Continuous.comp hA ((hi.comp continuous_fst).prodMk continuous_snd)) hA'
    (fun τ => hc τ (Subgroup.inclusion hle τ) rfl) hU
  obtain ⟨H, hH, -, hk, -⟩ := hG U hU
  refine ⟨K.map H3.subtype ⊓ H, (ho.isOpenMap_subtype_val _ hK).inter hH, fun s hs => ?_,
    fun τ σ e hτ => ⟨?_, hk σ (e ▸ hτ.2)⟩⟩
  · obtain ⟨t, -, rfl⟩ := hs.1
    exact t.2
  · obtain ⟨t, ht, e2⟩ := hτ.1
    obtain rfl : t = τ := Subtype.ext e2
    obtain rfl : Subgroup.inclusion hle t = σ := Subtype.ext e
    exact h t ht

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.RatioFieldCharacters
