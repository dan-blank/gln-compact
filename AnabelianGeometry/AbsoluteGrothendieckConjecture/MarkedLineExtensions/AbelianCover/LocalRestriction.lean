import AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.AbelianCover.CommonKernel

namespace AbsoluteGrothendieck.LocalLinesDensityOne.AbelianCover
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ProPCurveIsomorphisms AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions
noncomputable section

variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {pr : E →* AbsGaloisGroup₂ k} {M : ℕ+} {m : ℕ} {x : Fin (m + 3) → E} {p : ℕ} [Fact p.Prime] {ι : Kb k →+* Qb p}
  {F1 : Type} [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] {q : Uab pr M →* F1}
  {G1 : Subgroup (padicAbsGaloisGroup p)} {ρ1 : G1 →* MulAut F1} {s : G1 →* E} {n' : ℕ} {y1 : Fin n' → F1}
  {cb : Fin n' → Fin (m + 3)} {tb : Fin n' → E}
  {κ : E →* MulAut F1}

theorem gm_lc {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsIntegral K L] (z : L) :
    IsLocallyConstant (fun σ : L ≃ₐ[K] L => σ z) := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun σ => ⟨(fun τ => σ⁻¹ * τ) ⁻¹'
    (MulAction.stabilizer (L ≃ₐ[K] L) z : Set (L ≃ₐ[K] L)),
    (stabilizer_isOpen_of_isIntegral z).preimage (by fun_prop), by simp, fun τ hτ => ?_⟩
  have h : σ⁻¹ (τ z) = z := hτ
  rw [← congrArg σ h]
  exact (σ.apply_symm_apply _).symm

variable [CompactSpace E] [TotallyDisconnectedSpace E]

end
end AbsoluteGrothendieck.LocalLinesDensityOne.AbelianCover
