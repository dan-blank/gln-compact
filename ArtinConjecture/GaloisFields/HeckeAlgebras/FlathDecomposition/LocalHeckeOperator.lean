import ArtinConjecture.GaloisFields.Statements.CohomologyModel.TensorDescription
import ArtinConjecture.GaloisFields.HeckeAlgebras.SelectedVectors.GlobalOperatorExistence
import ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.DoubleCosetSum
import ArtinConjecture.GaloisFields.AutomorphicForms.ModerateGrowth.GelfandEigenvalues
import ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicSpaces.VanishingStability
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.FlathFixedSpaces
open ArtinGalois.HarmonicCochainModel ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

theorem orbit_sum_fixed {G Y : Type} [Group G] [AddCommGroup Y] [Module ℂ Y] (ρ : Representation ℂ G Y)
    (K : Subgroup G) (t : G) (hf : (MulAction.orbit K (t : G ⧸ K)).Finite) (v : Y) (hv : ∀ k ∈ K, ρ k v = v)
    (g : G) (hg : g ∈ K) :
    ρ g (∑ h ∈ hf.toFinset, ρ (Quotient.out h) v) = ∑ h ∈ hf.toFinset, ρ (Quotient.out h) v := by
  rw [map_sum]
  set k0 : K := ⟨g, hg⟩
  have key : ∀ h : G ⧸ K, ρ g (ρ (Quotient.out h) v) = ρ (Quotient.out (k0 • h)) v := by
    intro h
    have hmk : ((Quotient.out (k0 • h) : G) : G ⧸ K) = ((g * Quotient.out h : G) : G ⧸ K) := by
      rw [QuotientGroup.out_eq', show g * Quotient.out h = g • Quotient.out h from rfl,
        ← MulAction.Quotient.smul_mk, QuotientGroup.out_eq']
      rfl
    have hk := QuotientGroup.eq.1 hmk
    have he : g * Quotient.out h = Quotient.out (k0 • h) * ((Quotient.out (k0 • h))⁻¹ * (g * Quotient.out h)) := by
      group
    rw [← Module.End.mul_apply, ← map_mul, he, map_mul, Module.End.mul_apply, hv _ hk]
  refine Finset.sum_nbij' (fun h => k0 • h) (fun h => k0⁻¹ • h) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    rw [Set.Finite.mem_toFinset] at ha ⊢
    obtain ⟨k, rfl⟩ := ha
    exact ⟨k0 * k, mul_smul _ _ _⟩
  · intro a ha
    rw [Set.Finite.mem_toFinset] at ha ⊢
    obtain ⟨k, rfl⟩ := ha
    exact ⟨k0⁻¹ * k, mul_smul _ _ _⟩
  · intro a _; exact inv_smul_smul k0 a
  · intro a _; exact smul_inv_smul k0 a
  · intro a _; exact key a

end ArtinGaloisProofs.FlathFixedSpaces
