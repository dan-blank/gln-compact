import ArtinConjecture.AllFields.EveryField.Compressions.FlatRibbon
import ArtinConjecture.AllFieldsProofs.EveryField.ThinOperatorCompression.UniversalSolutionMap
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.Rat
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open Pat (OO)
open scoped Classical TensorProduct
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b m : ℕ} {S : D.K.Lev}

namespace Ctx

theorem _root_.ArtinAllFieldsProofs.ThinOperatorCompressionProduct.TA.le_of_regAt {R : Type} [CommRing R] {I 𝔭 : Ideal R} (h : RegAt I 𝔭) : I ≤ 𝔭 := by
  obtain ⟨hp, hreg⟩ := h
  intro y hy
  by_contra hn
  have hu : IsUnit (algebraMap R (Localization.AtPrime 𝔭) y) :=
    IsLocalization.map_units (Localization.AtPrime 𝔭) (⟨y, hn⟩ : 𝔭.primeCompl)
  have htop : I.map (algebraMap R (Localization.AtPrime 𝔭)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hy) hu
  have := hreg.toIsLocalRing
  have : Nontrivial (Localization.AtPrime 𝔭 ⧸ I.map (algebraMap R (Localization.AtPrime 𝔭))) := inferInstance
  rw [Ideal.Quotient.nontrivial_iff] at this
  exact this htop

variable {X : Ctx W A}

end Ctx
end ArtinAllFields.EF.Rat
