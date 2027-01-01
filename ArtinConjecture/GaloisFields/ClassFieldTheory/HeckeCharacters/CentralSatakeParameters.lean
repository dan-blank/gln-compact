import ArtinConjecture.GaloisFields.ClassFieldTheory.HeckeCharacters.CentralCharacterValues
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix
noncomputable section
namespace ArtinGaloisProofs.F8B_hk2
open ArtinGalois.Fam.F8B_hk2 ArtinGalois.Aut
open LocalCorrespondence (lf)

section sat
variable {K : Type} [Field K] [NumberField K]

theorem gl_one_mul_comm₄ {A : Type} [CommRing A] (s t : GL (Fin 1) A) : s * t = t * s := by
  rw [ArtinGaloisProofs.HeckeCharacterOfForm.gl1 s, ArtinGaloisProofs.HeckeCharacterOfForm.gl1 t, ← ArtinGaloisProofs.HeckeCharacterOfForm.diagonalUnit_mul₄, ← ArtinGaloisProofs.HeckeCharacterOfForm.diagonalUnit_mul₄, mul_comm]

theorem det_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (k : GL (Fin 1) A) :
    GeneralLinearGroup.det (GeneralLinearGroup.map f k) = Units.map f.toMonoidHom (GeneralLinearGroup.det k) :=
  Units.ext (by simp)

theorem characterForm_mul_localEmbedding {c : (RamanujanSelberg.Ad K)ˣ →* Circle} {w : RamanujanSelberg.Pl K}
    (hu : ∀ u : (w.adicCompletionIntegers K)ˣ, c (uF w (Units.map (w.adicCompletionIntegers K).subtype.toMonoidHom u)) = 1)
    (k : GL (Fin 1) (w.adicCompletion K)) (hk : k ∈ RamanujanSelberg.KO w 1) (g : RamanujanSelberg.G K 1) :
    toG c (g * RamanujanSelberg.finitePlaceEmbedding w k) = toG c g := by
  obtain ⟨k0, rfl⟩ := hk
  rw [characterForm_mul]
  have : toG c (RamanujanSelberg.finitePlaceEmbedding w (GeneralLinearGroup.map (w.adicCompletionIntegers K).subtype k0)) = 1 := by
    simp only [toG, det_jFin]
    rw [det_map]
    have := hu (GeneralLinearGroup.det k0)
    rw [this]; rfl
  rw [this, mul_one]

theorem satake_characterForm {c : (RamanujanSelberg.Ad K)ˣ →* Circle} {w : RamanujanSelberg.Pl K} (α : ℂ)
    (hu : ∀ u : (w.adicCompletionIntegers K)ˣ, c (uF w (Units.map (w.adicCompletionIntegers K).subtype.toMonoidHom u)) = 1)
    (hp : ∀ ϖ, RamanujanSelberg.Unif w ϖ → (c (uF w ϖ) : ℂ) = α) : RamanujanSelberg.Sat w (toG c) {α} := by
  refine ⟨by simp, fun k hk g => characterForm_mul_localEmbedding hu k hk g, fun ϖ hϖ i hi g => ?_⟩
  rw [ArtinGaloisProofs.HeckeCharacterOfForm.hecke_cen w _ (fun k => gl_one_mul_comm₄ _ _) _ (fun k hk g => characterForm_mul_localEmbedding hu k hk g) g]
  interval_cases i
  · simp [ArtinGaloisProofs.HeckeCharacterOfForm.diagonalUnit_zero, Multiset.esymm]
  · rw [characterForm_mul]
    simp only [toG, det_jFin, ArtinGaloisProofs.HeckeCharacterOfForm.det_diagonalUnit_fin_one]
    rw [hp ϖ hϖ]
    simp [Multiset.esymm, Multiset.powersetCard_one, mul_comm]

end sat
end ArtinGaloisProofs.F8B_hk2
