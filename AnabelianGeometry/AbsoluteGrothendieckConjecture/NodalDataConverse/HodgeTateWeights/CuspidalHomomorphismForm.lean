import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.HodgeTateWeights.MarkedGroupHomomorphisms

namespace AbsoluteGrothendieck.NodalDataConverse.HodgeTateWeights₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
  AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂
noncomputable section
variable {p : ℕ} [Fact p.Prime] {H0 : Subgroup (padicInertiaSubgroup p)}
variable {F : Type} [Group F] [TopologicalSpace F]

variable (p) in
def ht_K (S : Set F) : Submodule ℂ_[p] ((⊤ : Subgroup F) → ℂ_[p]) where
  carrier := {φ | isContinuousHomToCp p ⊤ φ ∧ ∀ d ∈ S, φ (iso0_t d) = 0}
  add_mem' := fun {a b} ha hb => ⟨(ContinuousPadicComplexHoms p ⊤).add_mem ha.1 hb.1, fun d hd => by
    rw [Pi.add_apply, ha.2 d hd, hb.2 d hd, add_zero]⟩
  zero_mem' := ⟨(ContinuousPadicComplexHoms p ⊤).zero_mem, fun _ _ => rfl⟩
  smul_mem' := fun c a ha => ⟨(ContinuousPadicComplexHoms p ⊤).smul_mem c ha.1, fun d hd => by
    rw [Pi.smul_apply, ha.2 d hd, smul_zero]⟩

variable [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {g m : ℕ}
  {α β : Fin g → F} {x : Fin (m + 1) → F} {ρ : H0 →* MulAut F}

end
end AbsoluteGrothendieck.NodalDataConverse.HodgeTateWeights₂
