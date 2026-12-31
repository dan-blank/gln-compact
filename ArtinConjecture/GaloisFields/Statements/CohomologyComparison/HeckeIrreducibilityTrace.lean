import ArtinConjecture.GaloisFields.Statements.CohomologyComparison.LocalSelections
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.Fam
def HeckeIrreducibleOfLocalLines : Prop := OrdinaryLocalLineOrZero → TwoBlockLocalLineOrZero → GenTw → HeckeIrreducibleOfComparison
end ArtinGalois.Fam
