import GaussianModel.MaassForms.Variety.Classes
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import GaussianModel.MaassForms.RichFields.UltraproductSubfields
import GaussianModel.Foundations.Slopes.TensorSlopes02
import GaussianModel.MaassForms.Variety.Degree.SystemHeight
import GaussianModel.MaassForms.Variety.Hull.Map
import GaussianModel.MaassForms.Adelic.Matrix
import GaussianModel.RankTwo.Lattices.RayClasses
import GaussianModel.MaassForms.RichFields.LimitsOfTypes
import GaussianModel.RankTwo.Foundations.Weights.Basic
import GaussianModel.RankTwo.Foundations.SampledSystems.Defs
import GaussianModel.RankTwo.Foundations.ValuedFields.Defs
import GaussianModel.RankTwo.Foundations.SampledSystems.Hull
import GaussianModel.RankTwo.BaseChange.ClassCalculus.TiltedHeights
import GaussianModel.MaassForms.Variety.Cut.Subspaces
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
import GaussianModel.MaassForms.RichFields.UltraproductRepresentatives
import GaussianModel.MaassForms.RichFields.CompositumEmbedding
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import GaussianModel.MaassForms.RichFields.GenericMaps
import GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests
import GaussianModel.MaassForms.RichFields.UltralimitMaps

namespace RankTwoForms.Descent.Sides
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls Points ValuedField

theorem avoids_point {L L' : Lin} [Sited L] [Sited L'] {ι : Type} [Finite ι] {u} {X : L.Sub ι} (x : Galois.Point L L') :
    Sites.Avoids u X → Sites.Avoids u (x X) := fun ⟨_, n, o⟩ => ⟨_, n, x.on o⟩

scoped macro "apart" : tactic => `(tactic| (intros; sites using [← avoids_emb, ← avoids_point]))

section
variable {K : Lin} [Tensor K] {P : Type} {w : Weight P} {N N' Z A B : K.Sub Unit} {R : K.Sub (Unit ⊕ Unit)} {T F W : Set Site} {Λ σ r : ℝ}

theorem excess_relImage_le (R : K.Sub (Unit ⊕ Unit)) (A B) : exc (R.relImage A) (R.relImage B) ≤ exc A B := by grw [exc_relImage_le₂]; simp

end

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] 
  {N : K.Sub Unit} {T F : Set Site}

end RankTwoForms.Descent.Sides
