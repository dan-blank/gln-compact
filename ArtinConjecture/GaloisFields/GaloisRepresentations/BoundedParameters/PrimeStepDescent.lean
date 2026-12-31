import ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedParameters.BoundednessAlongTowers
set_option autoImplicit false
set_option linter.all false
open NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinGaloisProofs.locBdJ
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.BoundedStepLemmas
open DworkFamily.St (Fld Qb)

def DescentProperty {k K : Fld} [NumberField k] [NumberField K] (hkK : k ≤ K) (SK : RamanujanSelberg.RealIsobaricSum K) (Q : RamanujanSelberg.Pl k → Prop)
    (r : LocalCorrespondence.Rec) (F : Fld) : Prop :=
  ∀ (hKF : K ≤ F) [NumberField F] (B : RamanujanSelberg.RealIsobaricSum F), IsSum B → (letI := ArtinGalois.alg hKF; EqAtAlmostAllPlaces (isobaricSumDatum B) (res F (isobaricSumDatum SK))) →
    ∀ φ : Fam F, OfSum r B φ → ∀ w : RamanujanSelberg.Pl F, (letI := ArtinGalois.alg (hkK.trans hKF); Q (w.under (𝓞 k))) → HasBoundedWeilImage (φ.fin w)

end ArtinGaloisProofs.locBdJ
