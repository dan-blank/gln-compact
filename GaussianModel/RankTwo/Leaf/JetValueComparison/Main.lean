import GaussianModel.RankTwo.Planes.Polynomials.Defs
import GaussianModel.RankTwo.Foundations.ValuedFields.Defs
import GaussianModel.MaassForms.Adelic.Matrix
import GaussianModel.RankTwo.Lattices.RayClasses
import GaussianModel.RankTwo.Foundations.SampledSystems.Defs
import GaussianModel.RankTwo.Foundations.Weights.RieszExtension
import GaussianModel.RankTwo.Planes.Polynomials.Jets
import GaussianModel.RankTwo.Planes.Matrices.Frame
import GaussianModel.RankTwo.Foundations.ValuedFields.Fibre
import GaussianModel.RankTwo.Foundations.ValuedFields.Support
import GaussianModel.MaassForms.Reduction.Valuation.ResidueField
import GaussianModel.MaassForms.Reduction.ValuationRanks.PoleRanks
import GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.Polynomial.GaussNorm
import GaussianModel.MaassForms.RichFields.IteratedUltraproduct
import GaussianModel.MaassForms.RichFields.UltralimitMaps
import GaussianModel.MaassForms.RichFields.CompositumEmbedding

namespace RankTwoForms.Leaf

instance : LinkClaims := ⟨fun _ H j => have ⟨O, h⟩ := JetValueComparison.exists_aligned H j; ⟨O, fun V => h.linked V (j V), fun ψ => h.units j ψ⟩⟩

end RankTwoForms.Leaf
