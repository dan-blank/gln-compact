import AnabelianGeometry.AbsoluteGrothendieckConjecture.ThickLeaves.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.IntermediateStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.WeightDuality
import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.Assembly.WeightZero

namespace AbsoluteGrothendieck.UniformWeights.DemushkinWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.T0 
noncomputable section

variable {p : ℕ} [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]

def homsOfWeight (ρ : H0 →* MulAut F) (V : Subgroup F) (k : ℤ) : Set (ContinuousPadicComplexHoms p V) :=
  {φ | ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ actionPreservesSubgroup p ρ H V ∧
    isCyclotomicEigenHom p ρ V H k (φ : V → ℂ_[p])}

theorem eig_mono {ρ : H0 →* MulAut F} {V : Subgroup F} {H H' : Subgroup (padicInertiaSubgroup p)} {k : ℤ}
    {φ : V → ℂ_[p]} (h : isCyclotomicEigenHom p ρ V H k φ) (hle : H' ≤ H) : isCyclotomicEigenHom p ρ V H' k φ :=
  ⟨h.1, fun σ hσ => h.2 σ (hle hσ)⟩

variable [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem exists_sen_eigenspace_eq_span_homsOfWeight {ρ : H0 →* MulAut F} (hG : GalHypS p H0 F ρ) (V : Subgroup F) (hV : IsOpen (V : Set F)) :
    ∃ Th, ThSpec p ρ V Th ∧ ∀ k : ℤ,
      Module.End.eigenspace Th (k : ℂ_[p]) = Submodule.span ℂ_[p] (homsOfWeight ρ V k) := by
  classical
  have hfd : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p V) := AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_fd ρ hG V hV
  obtain ⟨H, ι, _, bs, w, hH, hHH0, hK, hw⟩ := AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_basis ρ hG.2.2.2.2.2 V hV
  have hspec := AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_spec (diffQuotientLimitZero_of_ne_two hG.1) ρ V bs w H hH hHH0 hK hw
  refine ⟨_, hspec, fun k => le_antisymm ?_ ?_⟩
  · intro v hv
    rw [Module.End.mem_eigenspace_iff] at hv
    have h1 : AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_Th bs w v =
        bs.equivFun.symm (fun i => bs.equivFun v i * ((w i : ℤ) : ℂ_[p])) := by
      rw [Module.Basis.equivFun_symm_apply, AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_Th, Module.Basis.constr_apply_fintype]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
    have h2 := congrArg bs.equivFun (h1.symm.trans hv)
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.map_smul] at h2
    have hc : ∀ i, bs.equivFun v i * ((w i : ℤ) : ℂ_[p]) = (k : ℂ_[p]) * bs.equivFun v i :=
      fun i => by simpa using congrFun h2 i
    rw [← bs.sum_equivFun v]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : w i = k
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨H, hH, hHH0, hK, hi ▸ hw i⟩)
    · have hne : ((w i : ℤ) : ℂ_[p]) - (k : ℂ_[p]) ≠ 0 := by
        rw [sub_ne_zero]; exact_mod_cast hi
      have h0 : bs.equivFun v i = 0 := by
        have : bs.equivFun v i * (((w i : ℤ) : ℂ_[p]) - (k : ℂ_[p])) = 0 := by
          rw [mul_sub, hc i]; ring
        exact (mul_eq_zero.1 this).resolve_right hne
      rw [h0, zero_smul]
      exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro φ ⟨H', hH', hH'H0, hK', hE⟩
    exact Module.End.mem_eigenspace_iff.2 (hspec H' k φ hH' hH'H0 hK' hE)

end
end
end AbsoluteGrothendieck.UniformWeights.DemushkinWeights
