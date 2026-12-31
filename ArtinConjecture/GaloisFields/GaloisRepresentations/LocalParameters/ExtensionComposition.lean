import ArtinConjecture.GaloisFields.Statements.BrauerInduction.GeometricFrobenius
import ArtinConjecture.GaloisFields.AutomorphicForms.ClosedSpan.NearSatake
import ArtinConjecture.GaloisFields.AutomorphicForms.ClosedSpan.InducedBound
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.a12
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf)

theorem unrIn_top {k K L : DworkFamily.St.Fld} [NumberField k] [NumberField K] [NumberField L] (h1 : k ≤ K) (h2 : K ≤ L)
    {u : RamanujanSelberg.Pl k} {u' : RamanujanSelberg.Pl K} (hu' : letI := ArtinGalois.alg h1; u'.asIdeal.under (𝓞 k) = u.asIdeal)
    (h : ArtinGalois.BrauerParameterFamilies.UnrIn k L (h1.trans h2) u) : ArtinGalois.BrauerParameterFamilies.UnrIn K L h2 u' := by
  letI := ArtinGalois.alg h1; letI := ArtinGalois.alg h2; letI := ArtinGalois.alg (h1.trans h2)
  haveI : IsScalarTower (𝓞 k) (𝓞 K) (𝓞 L) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro P hP
  have hP' : P.asIdeal.under (𝓞 k) = u.asIdeal := by
    rw [← hu', ← hP]; rfl
  have he := h P hP'
  haveI : P.asIdeal.LiesOver u'.asIdeal := ⟨hP.symm⟩
  have ht := Ideal.ramificationIdx_tower (R := 𝓞 k) (S := 𝓞 K) (T := 𝓞 L) u'.asIdeal P.asIdeal
  rw [he] at ht
  exact (mul_eq_one.1 ht.symm).2

theorem galois_top {k K L : DworkFamily.St.Fld} [NumberField k] [NumberField K] [NumberField L] (h1 : k ≤ K) (h2 : K ≤ L)
    (hg : letI := ArtinGalois.alg (h1.trans h2); IsGalois k L) : letI := ArtinGalois.alg h2; IsGalois K L := by
  letI := ArtinGalois.alg h1; letI := ArtinGalois.alg h2; letI := ArtinGalois.alg (h1.trans h2)
  haveI : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact IsGalois.tower_top_of_isGalois k K L

end ArtinGaloisProofs.a12
