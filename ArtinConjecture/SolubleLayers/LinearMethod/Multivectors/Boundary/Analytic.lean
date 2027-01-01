import ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.MultivectorDefs
import ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.AnalyticCoordinates
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Annulus
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.BoundedVanishing
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology Chars
open Blk (H twist IsSec Off Frame)
variable {p : ℕ} [Fact p.Prime] {N : ℕ} {C A G G' : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup G'] [TopologicalSpace G']
  [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]
  [IsAlgClosed C] [FiniteDimensional C A] [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsScalarTower (PadicAlgCl p) C A]
  {V : Type} [Fintype V] {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)] [∀ v, HasQuad (K v)]
  {β : Blocks N A K} {loc : ∀ v, (K v)ˣ →ₜ* G} {z : Chars G C → ∀ δ : Blocks N A K, Multi δ} {E : Edge p G}

theorem enum_bijective (K : PField p) [FiniteDimensional ℚ_[p] K] [HasQuad K] :
    (Function.uncurry (enum K)).Bijective ∧ ∀ t j, side (enum K t j) = t := by
  have len (t) : (cmType K t).toList.length = half K := (Finset.length_toList _).trans (AnalyticCoordinates.card_cmType K t)
  have e (t j) : enum K t j = (cmType K t).toList[j.1]'(j.2.trans_eq (len t).symm) := List.getD_eq_getElem _ _ _
  have sd (t j) : side (enum K t j) = t := by
    have : enum K t j ∈ cmType K t := by rw [e]; exact Finset.mem_toList.1 (List.getElem_mem _)
    simpa [cmType] using this
  refine ⟨⟨?_, fun σ => ?_⟩, sd⟩
  · rintro ⟨t, i⟩ ⟨s, j⟩ (h : enum K t i = enum K s j)
    obtain rfl : t = s := by rw [← sd t i, h, sd]
    rw [e, e, (Finset.nodup_toList _).getElem_inj_iff] at h
    rw [Fin.ext h]
  · obtain ⟨j, lt, h⟩ := List.getElem_of_mem (a := σ) (l := (cmType K (side σ)).toList) (by simp [cmType])
    exact ⟨⟨side σ, j, len _ ▸ lt⟩, (e _ _).trans h⟩

end ArtinSoluble.L.Multivectors
