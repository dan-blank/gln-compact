import ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.FittingIdeal
import ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.PresentedModule
namespace ArtinSoluble.R.Divides
open Bundle RelFitting
variable {R ℭ P G ι : Type} [CommRing R] [CommRing ℭ] [Algebra R ℭ] [Group G] [Preorder ι] {u : R}
  {Z : Cplx ℭ G ι} {L : ι} (M : Z.Matrix L) (W : Bundle u P G) (N : Subgroup G) (Q : Finset P) (T : Submonoid R)

def Restricts : Prop :=
  ∀ (m : ℕ) (A : Type) [CommRing A] [Algebra R A] [Algebra ℭ A] [IsScalarTower R ℭ A] (η : G →* A),
    algebraMap R A (u ^ m) = 0 → (∀ t ∈ T, IsUnit (algebraMap R A t)) → InFitt W N Q η (M.fittT (algebraMap ℭ A) η)

variable {M W N Q T}

theorem Restricts.mono {T'} (h : Restricts M W N Q T) (hT : T ≤ T') : Restricts M W N Q T' :=
  fun m A _ _ _ _ η hu h' => h m A η hu fun t ht => h' t (hT ht)

end ArtinSoluble.R.Divides
