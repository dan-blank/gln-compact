import AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction
import AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources.ReductionToCurves
import AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources.DecompositionGroup
import AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.CharacterTrivialOnInertia
import AnabelianGeometry.ProPGrothendieckConjecture.LineCharacters.PlacesOfLine
import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part09
import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part12
import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part06
import AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources.PlacesOverRationalPoint
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.DiscreteValuationCase
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.Main
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.NumberFieldCase
import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.QuotientExtensionGroup

noncomputable section
namespace ProPGrothendieck.OpenImageReduction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.FreeGroupTowers
open ProPGrothendieck.HigherDimensionalSources (HasVarietySource)
section
variable {p : ℕ} [Fact p.Prime] {P : Set ℕ} {K k Q E : Type} [Field K] [CharZero K] [Field k] [Algebra K k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {j : Q →* E} {π : E →* (k ≃ₐ[K] k)}
theorem compactSpace_open_subgroup {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {R : Subgroup G} (o : IsOpen (R : Set G)) : CompactSpace R :=
  isCompact_iff_compactSpace.1 (R.isClosed_of_isOpen o).isCompact
variable {Ω Ω' : Type} [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {L : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω]
  [Field Ω'] [Algebra K Ω'] [IsAlgClosed Ω'] {M : IntermediateField K Ω'} [Algebra.IsAlgebraic M Ω']
end
end ProPGrothendieck.OpenImageReduction
