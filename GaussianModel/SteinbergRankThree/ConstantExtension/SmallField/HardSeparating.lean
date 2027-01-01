import GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.NeutralAutomorphism
import GaussianModel.SteinbergRankThree.Labels.GroundFields
import GaussianModel.RankTwo.BaseChange.ClassCalculus.TiltedHeights
import GaussianModel.MaassForms.Variety.Cut.Subspaces
import GaussianModel.MaassForms.Variety.Hull.Map
import GaussianModel.MaassForms.Variety.StableHull.CorankInOneField
import GaussianModel.MaassForms.Variety.Hull.Family
import GaussianModel.MaassForms.Variety.Cut.Rulings
import GaussianModel.MaassForms.Variety.IntersectionForm.ClassPolynomials
import GaussianModel.MaassForms.Variety.Volume.Main
import GaussianModel.MaassForms.Variety.Divisor.Petridis
import GaussianModel.MaassForms.Variety.IntersectionForm.Cycle
import GaussianModel.MaassForms.Variety.IntersectionForm.SharpSubvarieties
import Mathlib.Analysis.InnerProductSpace.Basic
import GaussianModel.RankTwo.BaseChange.Slopes.FrameExtension
import GaussianModel.RankTwo.BaseChange.Slopes.SlopeAdditivity
import GaussianModel.RankTwo.BaseChange.Slopes.FramesOfHeight
import GaussianModel.RankTwo.BaseChange.Slopes.Boxes
import GaussianModel.RankTwo.Foundations.SampledSystems.Embedding
import GaussianModel.RankTwo.Foundations.Weights.RieszExtension
import GaussianModel.MaassForms.Subsystems.Compactness.Subsystems
import GaussianModel.MaassForms.Classes.HallLemma
import GaussianModel.MaassForms.RichFields.CompositumEmbedding
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Extend
import GaussianModel.RankTwo.Lattices.RayClasses
import GaussianModel.MaassForms.RemoteFields.Defs
import GaussianModel.MaassForms.RemoteFields.Point.SingleElement
import GaussianModel.Foundations.Nullstellensatz.DeFinetti.SubmoduleInequality

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Maass.HardSubspace₂ Filter
open RankTwoForms.Hybrid (Strong)

namespace Constants.Small
variable {L K : Lin} {ι κ : Type} [Finite ι] [Finite κ]

theorem moved_emb [Ranked L] [Ranked K] (e : Emb L K) (X : L.Sub ι) (g : Mat (κ × ι) (κ × ι)) : moved (e X) g = moved X g := by
  simp only [moved, ← e.map_right, ← e.map_map, e.excess_hom_eq]

theorem separating_of_moved [Ranked L] [Ranked K] {P : Class L} {Q : Class K} (sep : Separating P)
    (f : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), P X → ∃ Y, Q Y ∧ ∀ (κ : Type) [Finite κ] g, moved (κ := κ) Y g = moved X g) : Separating Q := by
  obtain ⟨c, p, sep⟩ := sep
  refine ⟨c, p, fun J ε q => (sep J ε q).mono fun n h k g => ?_⟩
  obtain ⟨X, x, h⟩ := h k g
  obtain ⟨Y, y, e⟩ := f X x
  exact ⟨Y, y, by simpa only [e] using h⟩

end Constants.Small

open Constants.Small

end SteinbergRankThree
