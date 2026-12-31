import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.Derivation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RankOneTaylorMaps.LogExp
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.KummerLemma
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.Connection

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) (hgh : S.g = S.h)

theorem dAmem_thm : derivationPreservesLevel S := by
  intro n x hx
  obtain ⟨N, a, f, h, rfl⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.exists_eq_sum_fin_mono S n ⊤ hx
  rw [map_sum]
  refine Subring.sum_mem _ fun i _ => ?_
  rw [ainfDerivation_mono]
  refine AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.mono_mem_A_of_mem_lat_of_mem_OP (h i).1 (Subring.mul_mem _ ?_ (Subring.add_mem _
    (Subring.mul_mem _ ?_ (h i).2) (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pderiv_OP (h i).2)))
  · exact Subring.mem_inf.2 ⟨MvPowerSeries.isRestricted_C _ _, fun _ => Subfield.mem_top _⟩
  · exact Subring.mem_inf.2 ⟨MvPowerSeries.isRestricted_C _ _, fun _ => Subfield.mem_top _⟩

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
