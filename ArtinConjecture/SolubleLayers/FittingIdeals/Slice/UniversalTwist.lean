import ArtinConjecture.SolubleLayers.FittingIdeals.Slice.Twists
import ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.UniversalTwist
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.SelmerIdeal
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Models
import ArtinConjecture.SolubleLayers.Algebra.Determinants.Amitsur
namespace ArtinSoluble.R.Nine
open Polynomial Iwasawa IsLocalRing System

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {S T : Set (Place p)} {Λ B B' ν : Type} [CommRing Λ] [CommRing B]
  [Algebra Λ B] [CommRing B'] [Algebra Λ B'] [Fintype ν] [DecidableEq ν] {ρ : MatRep D.GK ν Λ} {E : ImagQuad p}

noncomputable def spec (ρ : MatRep D.GK ν Λ) (f : Iwasawa Λ (Cl D.K.toSubgroup S) →ₐ[Λ] B) : MatRep D.GK ν B :=
  (ρ.twistBy (toCl _ S)).map f.toRingHom

noncomputable def xi (ρ : MatRep D.GK ν Λ) (E : ImagQuad p) (S : Set (Place p)) : Iwasawa Λ (Cl D.K.toSubgroup S) :=
  (ρ.twistBy (toCl _ S)).SelmerDeterminant (Iwasawa Λ (Cl D.K.toSubgroup S)) E S

theorem deform {G σ : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [PComplete p Λ] [Finite σ] {g : σ → G}
    (hg : IsFreeFamily p g) (f : Iwasawa Λ G →ₐ[Λ] B) (b : σ → PowerSeries B) (hb : ∀ i, PowerSeries.constantCoeff (b i) = 1) :
    ∃ F : Iwasawa Λ G →ₐ[Λ] PowerSeries B, (∀ r, PowerSeries.constantCoeff (F r) = f r) ∧
      ∀ i, F (of Λ (g i)) = PowerSeries.C (f (of Λ (g i))) * b i := by
  obtain ⟨F, h1, h2, h3⟩ := Expansion.exists_deformation (σ' := Unit) hg f.toRingHom (fun i => b i - 1)
    fun i => by rw [map_sub, map_one, sub_eq_zero]; exact hb i
  exact ⟨⟨F, fun a => (h2 a).trans (by rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, f.commutes, PowerSeries.algebraMap_apply]; rfl)⟩,
    h1, fun i => (h3 i).trans (by rw [add_sub_cancel]; rfl)⟩

theorem charpolyRev_coeff_zero (M : Matrix ν ν Λ) : M.charpolyRev.coeff 0 = 1 := by simp [coeff_zero_eq_eval_zero]

variable [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ]

theorem isRep_twistBy (h : ρ.IsRep Λ S) (hS : IsLevel D.K S) :
    (ρ.twistBy (toCl _ S)).IsRep (Iwasawa Λ (Cl D.K.toSubgroup S)) S := by
  have := System.zpFinite hS
  exact (h.localHom (algebraMap Λ (Iwasawa Λ (Cl D.K.toSubgroup S)))).twist_cl (Main.isCont_univChar (p := p))

end ArtinSoluble.R.Nine
