import Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
open NumberField Filter
open scoped Classical
noncomputable section
namespace IcosahedralArtin.A
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
def symmetricSquareEulerFactor (a x : ℂ) : ℂ := (1 - a ^ 2 * x) * (1 - a * x) * (1 - x) ^ 2 * (1 - a⁻¹ * x) * (1 - a⁻¹ ^ 2 * x)
end IcosahedralArtin.A
