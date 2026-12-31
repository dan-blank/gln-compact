import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.FoxCocycle
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.CrossedHomEvaluation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.Statement

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices

open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {d : ℕ}
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
  {ρ : H0 →* MulAut F} {V : Subgroup F} {H : Subgroup (padicInertiaSubgroup p)} {g : Fin d → V}
variable (hg : IsFreeProPBasis p V d g) (hK : actionPreservesSubgroup p ρ H V)

theorem abelianizationMatrix_apply' (σ : padicInertiaSubgroup p) (h0 : σ ∈ H0) (hσ : σ ∈ H) (i j : Fin d) :
    abelianizationMatrix hg hK σ i j = padicAbelianization hg (restrictedAutomorphism hK ⟨σ, h0⟩ hσ (g i)) j :=
  abelianizationMatrix_apply hg hK ⟨σ, h0⟩ hσ i j

theorem foxMatrix_apply' (σ : padicInertiaSubgroup p) (h0 : σ ∈ H0) (hσ : σ ∈ H) (i j : Fin d) :
    foxMatrix hg hK σ i j = padicFoxDerivative hg (restrictedAutomorphism hK ⟨σ, h0⟩ hσ (g j)) i :=
  foxMatrix_apply hg hK ⟨σ, h0⟩ hσ i j

theorem eventually_fixes_truncatedFoxDerivative (hAct : isJointlyContinuousAction p H0 F ρ) (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p)))
    (hV : IsOpen (V : Set F)) (k : ℕ) :
    ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), ∀ (h0 : σ ∈ H0) (hσ : σ ∈ H) (i : Fin d),
      abelianizationModPow hg k (restrictedAutomorphism hK ⟨σ, h0⟩ hσ (g i)) = abelianizationModPow hg k (g i) ∧
      truncatedFoxDerivative hg k (restrictedAutomorphism hK ⟨σ, h0⟩ hσ (g i)) = truncatedFoxDerivative hg k (g i) := by
  set W : Fin d → Set V := fun i =>
    {v | abelianizationModPow hg k v = abelianizationModPow hg k (g i) ∧ truncatedFoxDerivative hg k v = truncatedFoxDerivative hg k (g i)} with hW
  have hWo : ∀ i, IsOpen (W i) := fun i =>
    ((abelianizationModPow_lc hg k).isOpen_fiber _).inter ((truncatedFoxDerivative_lc hg k).isOpen_fiber _)
  have hW'o : ∀ i, IsOpen (Subtype.val '' W i : Set F) := fun i =>
    hV.isOpenMap_subtype_val _ (hWo i)
  set T : Set H0 := ⋂ i, {σ : H0 | ρ σ (g i : F) ∈ Subtype.val '' W i} with hT
  have hTo : IsOpen T := isOpen_iInter_of_finite fun i =>
    (hW'o i).preimage (hAct.comp (continuous_id.prodMk continuous_const))
  have h1T : (1 : H0) ∈ T := by
    rw [hT, Set.mem_iInter]
    intro i
    exact ⟨g i, ⟨rfl, rfl⟩, by rw [map_one, MulAut.one_apply]⟩
  have hSo : IsOpen (Subtype.val '' T : Set (padicInertiaSubgroup p)) := hH0.isOpenMap_subtype_val _ hTo
  filter_upwards [hSo.mem_nhds ⟨1, h1T, rfl⟩] with σ hσS
  obtain ⟨σ', hσ'T, rfl⟩ := hσS
  intro h0 hσ i
  rw [hT, Set.mem_iInter] at hσ'T
  obtain ⟨v, hv, hvρ⟩ := hσ'T i
  have e : restrictedAutomorphism hK ⟨σ', h0⟩ hσ (g i) = v := Subtype.ext hvρ.symm
  rw [e]
  exact hv

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices
