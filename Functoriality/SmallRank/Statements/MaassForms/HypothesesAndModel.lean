import Functoriality.SmallRank.Statements.MaassForms.Classical
import Functoriality.SmallRank.Assembly.GaloisComparison.Main
open NumberField IsDedekindDomain UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups
noncomputable section
namespace MaassForm
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData AutomorphicComparison

def RatAsTotallyRealField : TotallyRealSubfield := ⟨⊥, inferInstance, inferInstance⟩

end MaassForm
