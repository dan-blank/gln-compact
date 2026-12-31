import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.FrobeniusDensity
import AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.Density
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroTame.Statement
import AnabelianGeometry.Foundations.Statements.MarkedCurves.FamilyCalculus
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroMaximalIdeal.Statement
import AnabelianGeometry.Foundations.Families.UltraproductLimits.GeneralIsomorphism
import AnabelianGeometry.Foundations.Statements.MarkedCurves.FamilyData
import AnabelianGeometry.Foundations.Families.UltraproductLimits.Isomorphism

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

section E0

variable {K : Type} [Field K] (l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K))

def TowerAutPairSubgroup : Subgroup (HE.GK K × RingAut (MarkedLineTower l a)) where
  carrier := {x | FixesLineCoordinate l a x.2 ∧ ∀ y : HE.Cl K, x.2 (cM l a y) = cM l a (x.1 y)}
  one_mem' := ⟨rfl, fun _ => rfl⟩
  mul_mem' := fun {x z} hx hz => by
    refine ⟨?_, fun y => ?_⟩
    · show x.2 (z.2 (tM l a)) = tM l a
      rw [hz.1, hx.1]
    · show x.2 (z.2 (cM l a y)) = cM l a (x.1 (z.1 y))
      rw [hz.2, hx.2]
  inv_mem' := fun {x} hx => by
    refine ⟨?_, fun y => ?_⟩
    · show x.2.symm (tM l a) = tM l a
      rw [RingEquiv.symm_apply_eq, hx.1]
    · show x.2.symm (cM l a y) = cM l a (x.1.symm y)
      rw [RingEquiv.symm_apply_eq, hx.2, AlgEquiv.apply_symm_apply]

abbrev TowerAutPairGroup : Type := ↥(TowerAutPairSubgroup l a)

def towerPairEmbedding (e : TowerAutPairGroup l a) : HE.GK K × (MarkedLineTower l a → MarkedLineTower l a) := (e.1.1, fun z => e.1.2 z)

@[reducible] def towerPointwiseTopology : TopologicalSpace (MarkedLineTower l a → MarkedLineTower l a) :=
  @Pi.topologicalSpace (MarkedLineTower l a) (fun _ => MarkedLineTower l a) (fun _ => ⊥)

instance towerPairGroup_topologicalSpace : TopologicalSpace (TowerAutPairGroup l a) :=
  TopologicalSpace.induced (towerPairEmbedding l a) (@instTopologicalSpaceProd _ _ _ (towerPointwiseTopology l a))

def towerPairProj : TowerAutPairGroup l a →* HE.GK K := (MonoidHom.fst _ _).comp (TowerAutPairSubgroup l a).subtype

variable {l a}

end E0

end HR
end G
end PadicSections
