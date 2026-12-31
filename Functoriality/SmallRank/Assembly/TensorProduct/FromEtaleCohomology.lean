import Functoriality.SmallRank.Assembly.TensorProduct.FromCohomology
import Functoriality.SmallRank.PadicHodgeTheory.CrystallineComparison.Main
namespace AutomorphicTensorProduct
def EtCoh : Prop := ∀ (l : ℕ) [Fact l.Prime], ∃ W : UnitarySimilitudeShimura.Coh l, UnitarySimilitudeShimura.WeilCoh W ∧ PerfectRingCohomology.EtIn W
theorem hasCoh (e : EtCoh) : UnitarySimilitudeShimura.HasCoh := fun l _ => let ⟨W, a, b⟩ := e l; ⟨W, a, PerfectRingCohomology.cris' l W a b⟩
theorem t1FromEt (e : EtCoh) : T1 := t1FromCoh (hasCoh e)
end AutomorphicTensorProduct
