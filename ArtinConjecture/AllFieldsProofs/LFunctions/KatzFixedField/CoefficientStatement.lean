import ArtinConjecture.SolubleLayers.CharacterMainConjecture.KatzMeasures
set_option autoImplicit false

noncomputable section
namespace ArtinAllFieldsProofs.C.Fixed
open ArtinSoluble ArtinSoluble.Z ArtinSoluble.C Filter Iwasawa System MatRep IsLocalRing

def Ext : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [CA.IsCNL W]
    [PComplete p W] [Algebra ℤ_[p] W] (y : W →+* ℂ_[p]), Function.Injective y → (∀ a : WittSubring p, (a : ℂ_[p]) ∈ y.range) →
    (∀ a, IsIntegral (WittSubring p) (y a)) →
    ∃ (W' : Type) (_ : CommRing W') (_ : IsDomain W') (_ : CA.IsCNL W') (_ : PComplete p W') (_ : Algebra ℤ_[p] W')
      (x' : W' →+* Ultra ℂ_[p]) (j : W →+* W'), IsCoeff x' ∧ Function.Injective j ∧ IsLocalHom j ∧
      (∀ a, x' (j a) = algebraMap ℂ_[p] (Ultra ℂ_[p]) (y a)) ∧ ∀ a : ℤ_[p], j (algebraMap ℤ_[p] W a) = algebraMap ℤ_[p] W' a

end ArtinAllFieldsProofs.C.Fixed
