import Functoriality.Icosahedral.CharacterRing.Differences
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace IcosahedralArtin.A.AutomorphicCharacterGenerators
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open SolubleTowers (HasFiniteLevel₅ Chf MatchesAlmostEverywhere₂)
open TotallyRealFunctoriality (IsTotallyRealOrCM₂)
open IcosahedralArtin.A.AutomorphicCharacterRing (Gd Z0 character_apply_eq_trace rank_eq matches_zero)

variable {F : Fld} [NumberField F]

def scalarRepresentation (χ : Gal F →* ℂˣ) : Gal F →* Mat 1 ℂ :=
  (Matrix.scalar (Fin 1) : ℂ →+* Mat 1 ℂ).toMonoidHom.comp ((Units.coeHom ℂ).comp χ)

omit [NumberField F] in
theorem scalarRepresentation_eq_one (χ : Gal F →* ℂˣ) (x : Gal F) (hx : χ x = 1) : scalarRepresentation χ x = 1 := by
  simp [scalarRepresentation, hx]

omit [NumberField F] in
theorem ch_scal1_eq_ext0 (χ : Gal F →* ℂˣ) : WeilDeligneTheory.ch (scalarRepresentation χ) = WeilDeligneTheory.subgroupExtendByZero₃ fun g => (χ g : ℂ) := by
  funext x
  unfold WeilDeligneTheory.ch WeilDeligneTheory.subgroupExtendByZero₃
  split_ifs
  · simp [scalarRepresentation]
  · rfl

omit [NumberField F] in
theorem finiteLevel_scalarRepresentation (χ : Gal F →* ℂˣ) (h : HasFiniteLevel₅ χ) : HasFiniteLevel₅ (scalarRepresentation χ) := by
  obtain ⟨N, fN, hN⟩ := h
  exact ⟨N, fN, fun g hg => scalarRepresentation_eq_one χ g (hN g hg)⟩

end IcosahedralArtin.A.AutomorphicCharacterGenerators
