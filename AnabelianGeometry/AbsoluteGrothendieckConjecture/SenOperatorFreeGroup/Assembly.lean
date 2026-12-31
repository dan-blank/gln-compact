import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.IntermediateStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.WeightEndomorphism.Assembly

namespace AbsoluteGrothendieck.SenOperatorFreeProP.GaloisTheorem
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem senOp_eq {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    (ρ : H0 →* MulAut F) (N : Subgroup F) (Th : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N))
    (hTh : ThSpec p ρ N Th) (hu : ∀ Th Th', ThSpec p ρ N Th → ThSpec p ρ N Th' → Th = Th') :
    SenOp p ρ N = Th := by
  classical
  have h : ∃ Th, ThSpec p ρ N Th := ⟨Th, hTh⟩
  unfold SenOp
  rw [dif_pos h]
  exact hu _ _ h.choose_spec hTh

theorem conjOp_eq {F : Type} [Group F] [TopologicalSpace F] (N : Subgroup F) (d : F)
    (c : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)) (hc : CSpecC p N d c)
    (hu : ∀ c c', CSpecC p N d c → CSpecC p N d c' → c = c') : ConjOp p N d = c := by
  classical
  have h : ∃ c, CSpecC p N d c := ⟨c, hc⟩
  unfold ConjOp
  rw [dif_pos h]
  exact hu _ _ h.choose_spec hc

theorem one_mem_inertia_Iset {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    (ρ : H0 →* MulAut F) : (1 : H0) ∈ NearIdentityGaloisElements p ρ := by
  refine ⟨?_, fun x => ?_⟩
  · simp [cyclotomicCharPadicInt₃, U2]
  · simp [map_one]

end
end AbsoluteGrothendieck.SenOperatorFreeProP.GaloisTheorem
