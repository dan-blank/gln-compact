import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.GraphFunctoriality.CorrespondingLevels
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.GraphFunctoriality.LevelStabilisers
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.GraphFunctoriality.Stabilisers

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.LevelTreeComparison AbsoluteGrothendieck.LevelTreeComparison.Ba AbsoluteGrothendieck.LevelTreeComparison.Lv
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups as_symm_cont as_cont)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsOpenNormalInExtension)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups Nod Can)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group F'] [TopologicalSpace F']
  [IsTopologicalGroup F']
theorem conj_inf_sup_residual {N : Subgroup F} (hN : N.Normal) (f : F) (X : Subgroup F) :
    cj f ((X ⊓ N) ⊔ Op p N) = (cj f X ⊓ N) ⊔ Op p N := by
  have h : f ∈ nz N := by rw [nz, Subgroup.normalizer_eq_top]; trivial
  rw [cj_sup_distrib, cj_inf_distrib, cj_Op_of_mem_nz h, mem_normaliser_iff_conj_eq.1 h]

theorem st_gen {N X : Subgroup F} {N2 Y : Subgroup F'} (hN : N.Normal) (hN2 : N2.Normal) {φ : F ≃* F'} {f : F'}
    (h : ((cj 1 X ⊓ N) ⊔ Op p N).map φ.toMonoidHom = (cj f Y ⊓ N2) ⊔ Op p N2) {d : F} (hd : d ∈ X) :
    cj (f⁻¹ * φ d * f) Y ⊓ N2 ≤ (Y ⊓ N2) ⊔ Op p N2 := by
  have h1 := map_cj_mulEquiv φ d ((cj 1 X ⊓ N) ⊔ Op p N)
  rw [conj_inf_sup_residual hN, cj_one_left, cj_eq_self_of_mem hd] at h1
  rw [cj_one_left] at h
  rw [h, ← conj_inf_sup_residual hN2] at h1
  have h2 := congrArg (cj f⁻¹) h1
  rw [cj_inv_cj₂, ← cj_mul_left, ← cj_mul_left, conj_inf_sup_residual hN2] at h2
  exact h2 ▸ le_sup_left

end

variable {Γ Γ' : Subgroup (padicAbsGaloisGroup p)} {E E' : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] [Group E'] [TopologicalSpace E']
  [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E'] {π : E →* Γ} {π' : E' →* Γ'}

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
