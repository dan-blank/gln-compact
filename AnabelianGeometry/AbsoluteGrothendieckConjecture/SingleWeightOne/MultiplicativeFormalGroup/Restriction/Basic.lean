import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.IntermediateStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.ChainRule
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionMaps.Frobenius

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) (hgh : S.g = S.h)

theorem constantCoeff_subst_of_constantCoeff_eq_zero {σ τ : Type*} [Finite σ] {a : σ → MvPowerSeries τ Cp} (ha : HasSubst a)
    (ha0 : ∀ s, constantCoeff (a s) = 0) (f : MvPowerSeries σ Cp) :
    constantCoeff (subst a f) = constantCoeff f := by
  have hf : f = C (constantCoeff f) + (f - C (constantCoeff f)) := by ring
  have h0 : constantCoeff (f - C (constantCoeff f)) = 0 := by simp
  rw [hf, subst_add ha, subst_C, map_add, constantCoeff_subst_eq_zero ha ha0 h0, map_add,
    constantCoeff_C, h0]
  simp

theorem restriction_Psi_mono (a : padicRationalSpace p S.h) (f : S.PS) :
    ainfExpMap S (S.mono a f) = f * S.expLin (S.lin a) := by
  exact groupAlgebraExpMap_single S a f

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
