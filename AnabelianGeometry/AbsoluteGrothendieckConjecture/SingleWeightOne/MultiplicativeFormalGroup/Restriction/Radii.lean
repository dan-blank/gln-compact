import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.Substitution
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.BinomialUnits
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LeafWitness.Radii

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key
  MvPowerSeries Finsupp Filter Topology

noncomputable section

variable {p : ℕ} [hpF : Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) (hgh : S.g = S.h)

theorem polyradiusGaussNorm_C_mul₂ {g : ℕ} (rh : Fin g → ℝ) (c : Cp) {f : MvPowerSeries (Fin g) Cp}
    (hf : IsRestricted rh f) (hrh : ∀ i, 0 < rh i) :
    polyradiusGaussNorm rh (C c * f) = ‖c‖ * polyradiusGaussNorm rh f := by
  rw [polyradiusGaussNorm_mul hrh (isRestricted_C rh c) hf]
  congr 1
  refine le_antisymm (polyradiusGaussNorm_le_of_forall_le (norm_nonneg _) fun t => ?_) ?_
  · rw [coeff_C]
    split_ifs with h
    · subst h; simp
    · simp
  · have := norm_coeff_mul_le_polyradiusGaussNorm (isRestricted_C rh c) 0
    simpa using this

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
