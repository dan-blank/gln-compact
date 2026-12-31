import Mathlib
import AnabelianGeometry.Foundations.Statements.SenTheory.SenOperatorFamily
noncomputable section
open Classical Matrix
namespace PadicSections.G.SectionDatumSenTheory
section D
variable {l : ℕ} [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l)
abbrev NodeMatrixFamily (l r : ℕ) [Fact l.Prime] := PruferNode l r → Matrix (Fin 2) (Fin 2) ℂ_[l]
end D
end PadicSections.G.SectionDatumSenTheory
