import ArtinConjecture.AllFieldsProofs.AutomorphicForms.Descent.MatchingRelations
import ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.BaseChange.Ascent
import ArtinConjecture.SolubleLayers.ZetaCocycles.Weil
import ArtinConjecture.SolubleLayers.FittingIdeals.GroundFields.ConstructionFromData
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ThetaMeasures.Desc.Match
open DworkFamily.St ArtinGalois.Aut ArtinGalois.Data NumberField Matrix
open LocalCorrespondence (WD lf LF)
open LocalCorrespondence.LF (deg nrm)

variable {N : Type} [Fintype N] [DecidableEq N]

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem unrAt_of_same {K : Fld} [NumberField K] {ρ : Rep p n} (hr : IsRep K ρ) {Q Q' : Ideal Zb} (hQ : Q.IsMaximal) (hQ' : Q'.IsMaximal)
    (e : Q'.under (𝓞 K) = Q.under (𝓞 K)) (h : RegularReciprocity.St.UnrAt K Q ρ) : RegularReciprocity.St.UnrAt K Q' ρ := by
  obtain ⟨g, hg, eg⟩ := (ArtinSoluble.R.Construct.samePl_iff (A := K) (w := ⟨Q', hQ'⟩) (v := ⟨Q, hQ⟩)).1 e
  intro s hs
  have m' : s ∈ (⟨Q', hQ'⟩ : ArtinSoluble.QPlace).I := hs.1
  rw [← eg] at m'
  have m : g⁻¹ * s * g ∈ Ine Q := ArtinSoluble.QPlace.mem_I_smul.1 m'
  have mk : g⁻¹ * s * g ∈ Gal K := mul_mem (mul_mem (inv_mem hg) hs.2) hg
  have k : ρ (g * (g⁻¹ * s * g)) = ρ g := by rw [hr.1 g hg _ mk, h _ ⟨m, mk⟩, mul_one]
  rw [show g * (g⁻¹ * s * g) = s * g by group, hr.1 s hs.2 g hg] at k
  exact mul_eq_right.1 k

end ThetaMeasures.Desc.Match
