import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.GaloisData
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.ActionOnGroupAlgebra

noncomputable section

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology

namespace AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

theorem padicInertiaSubgroup_smul_sub (σ : padicInertiaSubgroup p) (x y : ℂ_[p]) : σ • (x - y) = σ • x - σ • y :=
  map_sub (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) x y

theorem padicInertiaSubgroup_smul_padicInt_coe (σ : padicInertiaSubgroup p) (a : ℤ_[p]) : σ • (rankOneBaseCp p).ι a = (rankOneBaseCp p).ι a :=
  AbsoluteGrothendieck.LeafBundles.LeafBundleExample.ι_fix (rankOneBaseCp p) σ a

end AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData
