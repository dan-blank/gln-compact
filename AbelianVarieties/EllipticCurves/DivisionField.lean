import AbelianVarieties.EllipticCurves.TorsionPoints
import AbelianVarieties.EllipticCurves.TateBadReductionPoints

namespace Map
open WeierstrassCurve IntermediateField
open scoped Classical
variable {K : Type*} [Field K] (W : WeierstrassCurve K) {ℓ : ℕ}

variable [W.IsElliptic] (hℓ : (ℓ : K) ≠ 0)
include hℓ

lemma card_torsion_closure : Nat.card {P : Pt W (AlgebraicClosure K) // ℓ • P = 0} = ℓ ^ 2 :=
  card_torsion _ (by rwa [← map_natCast (algebraMap K _), _root_.map_ne_zero])

end Map
