import ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.Uniqueness

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
namespace ArtinGalois.Fam.DescentsExistUnique
open ArtinGalois.Fam

theorem n_join_holds : N_join := by
  intro _ hI _ _ hd hb
  have hu : DescentUniqueUpToSpan := ArtinGaloisProofs.DescentsExistUnique.uniq_holds hI hd
  intro B D A η hη K1 _ hK
  obtain ⟨φ0, g0⟩ := hd B D A η hη K1 hK
  have d0 := ArtinGaloisProofs.DescentsExistUnique.descE_of_good A hη hK g0
  refine ⟨⟨φ0, d0⟩, fun φ φ' h h' => hu B D A η hη K1 hK φ φ' h h',
    fun K2 _ φ1 φ2 r hK2 h1 h2 => hb hu B D A η hη K1 K2 φ1 φ2 r hK hK2 h1 h2, ?_⟩
  intro φ1 w P f a h1 hw hP hf ha
  refine (g0.2 w hw).2 P f a hP hf ?_
  obtain ⟨ψ, hψ, hne, hs⟩ := ha
  exact ⟨ψ, hu B D A η hη K1 hK φ1 φ0 h1 d0 ▸ hψ, hne, hs⟩

end ArtinGalois.Fam.DescentsExistUnique
