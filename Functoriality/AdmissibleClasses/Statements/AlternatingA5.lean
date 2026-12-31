import Functoriality.TensorProducts.Statements.Joint
open NumberField IntermediateField
namespace AutomorphicRepresentation
def Transfers (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (rec : LocalCorrespondence.Rec) : Prop :=
  Induction F rec (Automorphic rec fun rec _ _ _ _ => Rep.Rec rec) K ∧ BaseChange F rec (Automorphic rec fun rec _ _ _ _ => Rep.Rec rec) K
end AutomorphicRepresentation
