import Mathlib
import ZilberPink.Siegel.CommutativeAlgebraStatements
import ZilberPink.SiegelEffective.OptimalSubvarieties.NoetherianQuotients
set_option autoImplicit false

theorem SiegelZilberPink.F.finiteOrbitQuotient_of : SiegelZilberPink.F.N1 → SiegelZilberPink.F.FiniteOrbitQuotient := by
  intro n1 A G _ a Γ X 𝓕 𝓕' Spc Spc' hno h hfin hcl' hspc hspc' hs
  have hempty' : Closed X 𝓕' ∅ := (hcl' ∅).2 ⟨hno.empty, sat_empty⟩
  have hunion' : ∀ Y Z, Closed X 𝓕' Y → Closed X 𝓕' Z → Closed X 𝓕' (Y ∪ Z) := fun Y Z hY hZ => by
    rw [hcl'] at hY hZ ⊢
    exact ⟨hno.union _ _ hY.1 hZ.1, by rw [sat_union, hY.2, hZ.2]⟩
  have hX : chains X 𝓕' X = chains X 𝓕 X :=
    chains_stable_eq hcl' n1 hno h hfin (sat_subset h subset_rfl)
  refine ⟨⟨hempty', hunion', fun 𝒞 hne h𝒞 => hno.wf 𝒞 hne fun Y hY => ((hcl' Y).1 (h𝒞 Y hY)).1,
    hX ▸ hno.bdd⟩, fun W hW => subvariety_sat hcl' n1 hno h hfin hW, hX, ?_, ?_⟩
  · refine ⟨fun S' hS' => ?_, fun W' hW' => ?_⟩
    · obtain ⟨S, hS, rfl⟩ := (hspc' S').1 hS'
      exact subvariety_sat hcl' n1 hno h hfin (hs.1 S hS)
    · obtain ⟨Y, hY, rfl⟩ := exists_sat_eq hcl' n1 hno h hfin hW'
      obtain ⟨S, ⟨hS, hYS⟩, hleast⟩ := hs.2 Y hY
      refine ⟨sat a Γ S, ⟨(hspc' _).2 ⟨S, hS, rfl⟩, sat_mono hYS⟩, ?_⟩
      rintro S' ⟨hS', hYS'⟩
      obtain ⟨T, hT, rfl⟩ := (hspc' S').1 hS'
      have hTX : T ⊆ X := closed_subset (hs.1 T hT).1
      obtain ⟨γ, hγ, hYT⟩ := exists_subset_image n1 hno hfin hY (hs.1 T hT).1
        ((subset_sat h (closed_subset hY.1)).trans hYS')
      calc sat a Γ S ⊆ sat a Γ (a γ '' T) := sat_mono (hleast ⟨hspc T hT γ hγ, hYT⟩)
        _ = sat a Γ T := sat_image h hγ hTX
  · intro hopt V' hV'
    obtain ⟨V, hV, rfl⟩ := exists_sat_eq hcl' n1 hno h hfin hV'
    refine ((hopt V hV).image (sat a Γ)).subset ?_
    rintro W' ⟨hW', hW'V, hmax⟩
    obtain ⟨W, hW, hWV, rfl⟩ := exists_sat_eq_of_subset hcl' n1 hno h hfin hW' hV.1 hW'V
    refine ⟨W, ⟨hW, hWV, fun U hU hWU hUV => ?_⟩, rfl⟩
    have := hmax (sat a Γ U) (subvariety_sat hcl' n1 hno h hfin hU)
      (sat_ssubset n1 hno h hfin hW hU hWU) (sat_mono hUV)
    rwa [defect_sat hcl' n1 hno h hfin hspc hspc' hs hW,
      defect_sat hcl' n1 hno h hfin hspc hspc' hs hU] at this
