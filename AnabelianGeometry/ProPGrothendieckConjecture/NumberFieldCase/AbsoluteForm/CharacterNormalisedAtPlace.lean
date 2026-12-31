import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.SubPadicGalois
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.ProPGroup
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.CommonKernel
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.ThreePoints
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.PuncturedCurves.TripodFreeFactor.DecompositionGroupSection
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.NonabelianOpenSubgroups
import AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.AlgebraicSubextensionFinite

noncomputable section
namespace ProPGrothendieck.NumberFieldCase₂.W
open IntermediateField
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {F : IntermediateField ℚ Ω} [Algebra.IsAlgebraic F Ω] {V : ValuationSubring Ω} {p : ℕ} [Fact p.Prime]
theorem exists_finiteDimensional_algebraic_subfield_of_fg {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {F : IntermediateField k Ω} (f : F.FG) : ∃ K ≤ F, FiniteDimensional k K ∧ ∀ x ∈ F, IsAlgebraic k x → x ∈ K := by
  have le : F ⊓ algebraicClosure k Ω ≤ F := inf_le_left
  have : Algebra.IsAlgebraic k (F ⊓ algebraicClosure k Ω :) := ⟨fun x => isAlgebraic_iff.2 (mem_algebraicClosure_iff.1 x.2.2)⟩
  have : Algebra.EssFiniteType k (extendScalars le) := essFiniteType_iff.2 f
  exact ⟨_, le, finite_of_isAlgebraic_of_essFiniteType k _ (extendScalars le), fun x u v => ⟨u, mem_algebraicClosure_iff.2 v⟩⟩
end ProPGrothendieck.NumberFieldCase₂.W
