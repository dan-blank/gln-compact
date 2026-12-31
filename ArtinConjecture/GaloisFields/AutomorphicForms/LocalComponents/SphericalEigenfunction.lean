import ArtinConjecture.GaloisFields.Statements.SpectralMembers.SplitPeriodLinearity
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ConjugatePlaceSphericalVector
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.Sp ArtinGalois.AutomorphicHeckeAnalysis.HasSobolevSmoothness

theorem conjOf_mem {k : Fld} [NumberField k] [IsCMField k] (Tw : Tower2 k) {w : RamanujanSelberg.Pl k} (hw : w ∈ Tw.S) :
    conjOf w ∈ Tw.S := by
  unfold conjOf
  split_ifs with h
  · have hc := h.choose_spec
    have hw' : w ∈ Tw.Sd ∪ Tw.Sf := hw
    show h.choose ∈ Tw.Sd ∪ Tw.Sf
    rcases Finset.mem_union.1 hw' with hd | hf
    · exact Finset.mem_union_left _ ((Tw.splitD w hd).2 _ hc)
    · exact Finset.mem_union_right _ ((Tw.splitF w hf).2 _ hc)
  · exact hw

theorem sph_of_eig {k : Fld} [NumberField k] {N : ℕ} {Sg : Finset (RamanujanSelberg.Pl k)} {F : RamanujanSelberg.G k N → ℂ} {J : ℕ}
    {φ : Fin J → RamanujanSelberg.G k N → ℂ} {a : Fin J → RamanujanSelberg.Pl k → Multiset ℂ} (hE : EigDec Sg F J φ a) (j : Fin J) :
    ArtinGalois.Aut.Sph (φ j) := by
  unfold ArtinGalois.Aut.Sph
  refine Filter.eventually_cofinite.2 ((Sg.finite_toSet).subset fun w hw => ?_)
  by_contra hn
  exact hw ⟨a j w, hE.2.2.1 j w hn⟩

end ArtinGaloisProofs.ConjugatePlaceSphericalVector

open NumberField
open scoped Classical
