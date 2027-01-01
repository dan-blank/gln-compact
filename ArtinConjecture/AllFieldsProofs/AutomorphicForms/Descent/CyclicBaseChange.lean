import ArtinConjecture.AllFieldsProofs.AutomorphicForms.Descent.MatchingRelations
import ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.SolvableTower
import ArtinConjecture.GaloisFields.AutomorphicForms.ComplexParameters.Defs
import ArtinConjecture.GaloisFields.Statements.RankinSelberg.TotallyComplexFields
import ArtinConjecture.SolubleLayers.ZetaCocycles.BaseChange
import ArtinConjecture.SolubleLayers.ZetaCocycles.Weil
import ArtinConjecture.SolubleLayers.ZetaCocycles.Twists
import ArtinConjecture.GaloisFields.Families.Statements.BaseChangeAndAxis
import ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
import ArtinConjecture.GaloisFields.Assembly.MainTheorems.AlgebraicClosurePlaces
import ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.Main
import ArtinConjecture.GaloisFields.AutomorphicForms.ComplexParameters.Main
import ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.SphericalVector
import ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.SphericalCuspidal
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ThetaMeasures.Desc.BCStep
open DworkFamily.St ArtinGalois.Aut ArtinGalois.Data NumberField Filter
open ArtinSoluble.Z.Form.FC ArtinGaloisProofs.F8T_tower

variable {F K : Fld} [NumberField F] [NumberField K]

theorem strong_multiplicity_one_input : ArtinGalois.Fam.StrongMultiplicityOneHypothesis :=
  have h := ArtinGalois.Fam.localParametersOfSameSpace_holds ArtinGalois.Fam.nonzeroMembersCuspidalSameSpace_holds
  ArtinGalois.Fam.strong_multiplicity_one_holds h.1 h.2 ArtinGalois.Fam.uniqueComplexParameter_holds (ArtinGalois.Fam.sphericalVectorOfLocalParameters_holds₂ ArtinGalois.Fam.nonzeroMembersCuspidalSameSpace_holds h.1 h.2)

theorem satAt_unique {n : ℕ} {φ : RamanujanSelberg.G F n → ℂ} (pos : 0 < n) (cu : RamanujanSelberg.IsCuspForm φ) (sp : Sph φ) {v : RamanujanSelberg.Pl F}
    {ψ ψ' : RamanujanSelberg.G F n → ℂ} {a b : Multiset ℂ} (h : ψ ∈ SatakeSpan φ) (n0 : ψ ≠ 0) (s : RamanujanSelberg.Sat v ψ a) (h' : ψ' ∈ SatakeSpan φ)
    (n0' : ψ' ≠ 0) (s' : RamanujanSelberg.Sat v ψ' b) : a = b := by
  obtain ⟨-, -, ⟨ar, ε, r, L⟩, -⟩ := LocalCorrespondence.local_langlands_of_supercuspidal_correspondence LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  obtain ⟨⟨V, par⟩, -, e⟩ := (strong_multiplicity_one_input F n φ pos ⟨cu, sp⟩).1 ar ε r L v
  obtain ⟨Φ, d⟩ := ArtinSoluble.Z.Form.FC.exists_frob (LocalCorrespondence.lf v)
  exact (((e V a par).1 ⟨ψ, h, n0, s⟩).2 Φ d).symm.trans (((e V b par).1 ⟨ψ', h', n0', s'⟩).2 Φ d)

theorem cuspForm_self_mem_span {E : Type} [Field E] [NumberField E] {n : ℕ} {φ : RamanujanSelberg.G E n → ℂ} (cu : RamanujanSelberg.IsCuspForm φ)
    (sp : Sph φ) : φ ∈ SatakeSpan φ :=
  Submodule.subset_span ⟨sp, cu, .of_forall fun _ _ h => h⟩

theorem tendsto_under {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] :
    Tendsto (fun w : RamanujanSelberg.Pl L => w.under (𝓞 E)) cofinite cofinite := by
  refine Filter.Tendsto.cofinite_of_finite_preimage_singleton fun v => ?_
  refine Set.Finite.subset (Set.Finite.preimage (fun _ _ _ _ h => IsDedekindDomain.HeightOneSpectrum.ext h)
    (IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 L))) fun w hw => ?_
  have e : w.under (𝓞 E) = v := hw
  exact ⟨w.isPrime, ⟨by rw [← e]; rfl⟩⟩

end ThetaMeasures.Desc.BCStep
