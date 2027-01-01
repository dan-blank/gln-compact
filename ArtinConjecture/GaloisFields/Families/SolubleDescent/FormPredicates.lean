import Mathlib
import ArtinConjecture.GaloisFields.Families.Statements.Defs
import ArtinConjecture.GaloisFields.Statements.HidaFamilies.Loci
import ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.Basic
import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.Basic
import ArtinConjecture.GaloisFields.Families.Statements.BaseChangeAndAxis
import ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.SphericalForms
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyInductionBase
open ArtinGalois.Fam
open DworkFamily.St (Fld Ql)
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem self_mem_space_of_spherical {φ : RamanujanSelberg.G F n → ℂ} (hc : RamanujanSelberg.IsCuspForm φ) (hS : ArtinGalois.Aut.Sph φ) : φ ∈ ArtinGalois.Aut.SatakeSpan φ :=
  Submodule.subset_span ⟨hS, hc, Filter.Eventually.of_forall fun _ _ h => h⟩

theorem eventually_satake_of_space_eq {φ φ' : RamanujanSelberg.G F n → ℂ} (hc : RamanujanSelberg.IsCuspForm φ) (hS : ArtinGalois.Aut.Sph φ)
    (he : ArtinGalois.Aut.SatakeSpan φ = ArtinGalois.Aut.SatakeSpan φ') : ∀ᶠ u in cofinite, ∀ a, RamanujanSelberg.Sat u φ' a → RamanujanSelberg.Sat u φ a := by
  have hm := self_mem_space_of_spherical hc hS
  rw [he] at hm
  obtain ⟨m, a0, f, hf⟩ := Submodule.mem_span_set'.1 hm
  filter_upwards [eventually_all.2 fun i => (f i).2.2.2] with u hu d hd
  have : φ ∈ ArtinGaloisProofs.b1_b91.satSub u d hd.1 := by
    rw [← hf]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hu i d hd)
  exact this

end ArtinGaloisProofs.FamilyInductionBase
