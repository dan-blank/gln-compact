import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.GaussField
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.CompletedAlgebraicClosure
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.Embedding
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.Base
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.Base.Bounds

namespace AbsoluteGrothendieck.GaussPointSenTheory.G

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.GaussPointSenTheory.Stmt

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem pkg_exists (d : ℕ) : Nonempty (gaussFieldModel p d) := by
  obtain ⟨Ga⟩ := gauss_exists (completedMaxUnramified p) d
  obtain ⟨Cl⟩ := nonempty_completedAlgClosure p Ga.H
  obtain ⟨Io⟩ := nonempty_equivariantPadicComplexEmbedding Cl Ga.iK Ga.baseEmbedding_norm (gaussField_mem_fieldRange_of_isAlgebraic p Ga)
  exact ⟨⟨Ga, Cl, Io, gaussField_mem_fieldRange_of_isAlgebraic p Ga⟩⟩

end

end AbsoluteGrothendieck.GaussPointSenTheory.G
