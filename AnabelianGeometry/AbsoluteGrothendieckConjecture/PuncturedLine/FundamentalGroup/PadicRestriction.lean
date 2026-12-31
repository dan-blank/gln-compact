import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkedExtensions.GeneratorsAtInfinity
import Mathlib.GroupTheory.RegularWreathProduct
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.DecompositionGroups.EmbeddingImage
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.FundamentalGroup.ConstantExtension
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.LocalEquivalenceStatement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.AbelianCover.LocalRestriction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Assembly.Cardinality

namespace AbsoluteGrothendieck.PuncturedLineGroup.LineFundamentalGroup
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.In AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia AbsoluteGrothendieck.GenusZeroProLGluing AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProLQuotientsDensityOne NumberField IsDedekindDomain
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable {p : ℕ} [Fact p.Prime]

theorem as_iff (hP : ProfiniteSurfaceGroupLocal.IsGaloisGroupUnramifiedOutside p) (hC : LocalTheoremConverse p) (hQ : CurveQuotientField p) : LocalTheoremEquivalence p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x a1 a2 a3 a4 a5 a6 a7
  refine ⟨hP hp Γ E π g n α β x a1 a2 a3 a4 a5 a6 a7, fun h => ?_⟩
  obtain ⟨KK, _, _, ac, a⟩ := hQ Γ E π g n x True a2 h
  exact (hC hp Γ E π g n α β x KK ac a1 a2 a3 a4 a5 a6 a7 a).2

end
end AbsoluteGrothendieck.PuncturedLineGroup.LineFundamentalGroup
