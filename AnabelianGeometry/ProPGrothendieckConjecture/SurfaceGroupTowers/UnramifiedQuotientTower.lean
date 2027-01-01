import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.SemilinearAdjoin
import AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Genus
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.PlaceOrbits

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
variable {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [T2Space Q]
  {M : Type} [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
omit [TopologicalSpace Q] [T2Space Q] in
theorem mem_act (π : GaM M →* Q) (hs : Function.Surjective π) : ∃ af : Q →* RingAut (CrossedProductExtension.Fx π),
    ∀ γ z, ((af (π γ) z : CrossedProductExtension.Fx π) : AlgebraicClosure M) = γ z := by
  have kp : ∀ (γ : GaM M) w, w ∈ CrossedProductExtension.Fx π → γ w ∈ CrossedProductExtension.Fx π := fun γ w hw δ => by
    have := hw ⟨γ⁻¹ * δ * γ, by simpa using π.normal_ker.conj_mem _ δ.2 γ⁻¹⟩
    have h2 := congrArg γ this
    change γ (γ.symm ((δ : GaM M) (γ w))) = _ at h2
    rwa [AlgEquiv.apply_symm_apply] at h2
  have ex : ∀ d, ∃ t : RingAut (CrossedProductExtension.Fx π), ∀ γ, π γ = d → ∀ z, ((t z : CrossedProductExtension.Fx π) : AlgebraicClosure M) = γ z := fun d => by
    obtain ⟨γ, rfl⟩ := hs d
    obtain ⟨t, ht⟩ := exists_ringAut_restrict_of_range_stable (algebraMap (CrossedProductExtension.Fx π) (AlgebraicClosure M)) γ.toRingEquiv fun w =>
      ⟨fun ⟨z, hz⟩ => ⟨⟨w, by simpa using kp γ⁻¹ (γ w) (by rw [show γ w = z from hz.symm]; exact z.2)⟩, rfl⟩,
        fun ⟨z, hz⟩ => ⟨⟨γ w, kp γ w (hz ▸ z.2)⟩, rfl⟩⟩
    refine ⟨t, fun γ' h z => (ht z).trans ?_⟩
    have := congrArg γ (z.2 ⟨γ⁻¹ * γ', by simp [h]⟩)
    change γ (γ.symm (γ' z)) = _ at this
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  choose f hf using ex
  refine ⟨MonoidHom.mk' f fun d e => ?_, fun γ => hf _ γ rfl⟩
  obtain ⟨γ, rfl⟩ := hs d
  obtain ⟨δ, rfl⟩ := hs e
  refine RingEquiv.ext fun z => Subtype.ext ?_
  rw [hf _ (γ * δ) (map_mul _ _ _)]
  show _ = ((f (π γ) (f (π δ) z) : CrossedProductExtension.Fx π) : AlgebraicClosure M)
  rw [hf _ γ rfl, hf _ δ rfl]
  rfl
end ProPGrothendieck
