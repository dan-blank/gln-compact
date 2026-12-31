import Functoriality.SmallRank.Statements.TensorProductLifting.Hypotheses
namespace TensorProductLifting
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData AutomorphicComparison SymplecticTransfer WhittakerFunctionals MaassForm
structure Model extends ExplicitHypotheses.Model where
  X : ∀ (m : ℕ) (h : m.Prime) (h2 : m ≠ 2), Ext (W9 m h h2)
end TensorProductLifting
