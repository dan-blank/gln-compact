import ArtinConjecture.GaloisFields.AutomorphicForms.GaloisBaseChange.NiceTwists
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.BaseChangeGaloisConductor
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction
open LocalCorrespondence (lf WD)

section ae
variable {F : Type} [Field F] [NumberField F]
theorem ae_symm {a b : Dat F} (h : EqAtAlmostAllPlaces a b) : EqAtAlmostAllPlaces b a := h.mono fun _ h m hm => (h m hm).symm
theorem ae_trans {a b c : Dat F} (h : EqAtAlmostAllPlaces a b) (h' : EqAtAlmostAllPlaces b c) : EqAtAlmostAllPlaces a c :=
  (h.and h').mono fun _ h m hm => (h.1 m hm).trans (h.2 m hm)
theorem ae_mul {a b c d : Dat F} (h : EqAtAlmostAllPlaces a b) (h' : EqAtAlmostAllPlaces c d) : EqAtAlmostAllPlaces (a * c) (b * d) :=
  (h.and h').mono fun _ h m hm => by simp only [Pi.mul_apply]; rw [h.1 m hm, h.2 m hm]
theorem ae_refl (a : Dat F) : EqAtAlmostAllPlaces a a := Filter.Eventually.of_forall fun _ _ _ => rfl
end ae

theorem condLe_mono {ε : LocalCorrespondence.EpsilonFactorFunction} {x : LocalCorrespondence.LF} {D : LocalCorrespondence.Ms x} {n : ℕ} {V : WD x n} {c c' : ℕ}
    (h : CondLe ε D V c) (hc : c ≤ c') : CondLe ε D V c' := by
  intro Φ hΦ
  obtain ⟨b, f, hf, h⟩ := h Φ hΦ
  exact ⟨b, f, hf.trans (by exact_mod_cast hc), h⟩

end ArtinGaloisProofs.BaseChangeGaloisConductor
