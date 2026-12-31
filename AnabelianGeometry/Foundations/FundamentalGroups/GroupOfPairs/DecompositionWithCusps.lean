import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.Defs

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

def deckToTowerPairKer {K : Type} [Field K] (l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K)) :
    MarkedLineGaloisGroup l a →* (towerPairProj l a).ker where
  toFun σ := ⟨⟨(1, σ.toRingEquiv), ⟨σ.commutes _, fun _ => σ.commutes _⟩⟩, MonoidHom.mem_ker.mpr rfl⟩
  map_one' := Subtype.ext (Subtype.ext (Prod.ext rfl (RingEquiv.ext fun _ => rfl)))
  map_mul' := fun _ _ => Subtype.ext (Subtype.ext (Prod.ext (mul_one 1).symm (RingEquiv.ext fun _ => rfl)))

def CuspsGenerateInertia {K : Type} [Field K] (l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K))
    [IsTopologicalGroup (TowerAutPairGroup l a)] (c0 : Fin n → (towerPairProj l a).ker) : Prop :=
  ∀ i, ∃ W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a),
    twOverSet (HE.Cl K) (RatFunc (HE.Cl K)) {V | OverPt (a i) V} _ W.1 ∧
    (twStab W).map (deckToTowerPairKer l a) = (Subgroup.zpowers (c0 i)).topologicalClosure

end HR
end G
end PadicSections
