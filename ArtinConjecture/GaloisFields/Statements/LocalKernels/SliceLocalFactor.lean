import ArtinConjecture.GaloisFields.Statements.LocalKernels.SliceRegularity
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8

variable {k : Fld} [NumberField k] [IsCMField k]

theorem split_place_mem_placesAbove (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) : (g.Qs v h).w ∈ ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v := by
  simp [ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄, h]
theorem conjOf_split_place_mem_placesAbove (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) :
    conjOf (g.Qs v h).w ∈ ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v := by
  simp [ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄, h]
theorem inert_place_mem_placesAbove (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) : (g.Qi v h).w ∈ ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v := by
  simp [ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄, h]

def splitPlacePoint (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) {r : ℕ}
    (e : (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).K ≃+* (g.Qs v h).x.K) (a₁ a₂ : (g.Qs v h).x.G r) :
    GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r :=
  Pi.mulSingle (⟨_, split_place_mem_placesAbove g v h⟩ : ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) a₁ *
    Pi.mulSingle (⟨_, conjOf_split_place_mem_placesAbove g v h⟩ : ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (Matrix.GeneralLinearGroup.map e.symm.toRingHom a₂)

def inertPlacePoint (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) {r : ℕ} (a : (g.Qi v h).x.G r) :
    GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r :=
  Pi.mulSingle (⟨_, inert_place_mem_placesAbove g v h⟩ : ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) a

def splitLocalSliceFactor (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) {r : ℕ}
    (e : (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).K ≃+* (g.Qs v h).x.K) {N : ℕ}
    (Φ : Matrix (Fin N) (Fin N) (g.Qs v h).x.K → ℂ) (M : ℝ) (j : ℤ) (y : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r) : ℂ :=
  if ‖(y ⟨_, split_place_mem_placesAbove g v h⟩).val.det‖ * ‖(y ⟨_, conjOf_split_place_mem_placesAbove g v h⟩).val.det‖ = (RamanujanSelberg.q v.1 : ℝ) ^ (-j) then
    (g.Qs v h).SplitSliceIntegral N r Φ (y ⟨_, split_place_mem_placesAbove g v h⟩) (Matrix.GeneralLinearGroup.map e.toRingHom (y ⟨_, conjOf_split_place_mem_placesAbove g v h⟩)) *
      ((‖(y ⟨_, split_place_mem_placesAbove g v h⟩).val.det‖ * ‖(y ⟨_, conjOf_split_place_mem_placesAbove g v h⟩).val.det‖ : ℝ) : ℂ) ^ (M : ℂ)
  else 0

def localOrbitalSliceInert (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) {r N : ℕ}
    (Φ : Matrix (Fin N) (Fin N) (g.Qi v h).x.K → ℂ) (M : ℝ) (j : ℤ) (y : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r) : ℂ :=
  if ‖(y ⟨_, inert_place_mem_placesAbove g v h⟩).val.det‖ = (RamanujanSelberg.q v.1 : ℝ) ^ (-j) then
    (g.Qi v h).InertSliceIntegral N r Φ (y ⟨_, inert_place_mem_placesAbove g v h⟩) * ((‖(y ⟨_, inert_place_mem_placesAbove g v h⟩).val.det‖ : ℝ) : ℂ) ^ (M : ℂ)
  else 0

end ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound
