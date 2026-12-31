import Functoriality.SmallRank.Assembly.TensorProduct.FromEtaleCohomology
import Functoriality.SmallRank.EtaleCohomology.WeilCohomology.Theorems
namespace AutomorphicTensorProduct
theorem etCoh : EtCoh := fun l _ => ⟨EtaleCohomologyTheory.W l, EtaleCohomologyTheory.weilCoh l, EtaleCohomologyTheory.etIn l⟩
theorem tensor : T1 := t1FromEt etCoh
end AutomorphicTensorProduct
