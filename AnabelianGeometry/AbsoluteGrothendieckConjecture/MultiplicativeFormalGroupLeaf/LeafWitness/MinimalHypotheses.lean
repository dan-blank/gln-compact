import AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LeafWitness.WitnessFromTaylorMapsKey
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionSections.BijectivityAndNormBoundKey
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RankOneTaylorMaps.CoefficientBound
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RankOneTaylorMaps.LeafTaylorMap
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.TaylorChangeOfLevel.ChangeOfLevel

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.De AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionSections
  AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneTaylorMaps AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.TauI MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem multiIndexTotalDegree_fin_one (I : Fin 1 →₀ ℕ) : multiIndexTotalDegree I = I 0 := by
  rw [multiIndexTotalDegree, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_one]

def taylorSectionCompatible (P : discreteValuedGaloisData p Cp G) (hp3 : 3 ≤ p) : Prop :=
  ∀ n (f : (rankOneBase P).integralPowerSeries),
    levelTaylorRestrict P n (integralRestrictionSection P (levelRestrictionInjective_thm P hp3) (levelRestrictionSurjective_thm P hp3) n f) =
      MvPowerSeries.map (((rankOneBase P).A n ⊤).subtype.comp
        (integralRestrictionSection P (levelRestrictionInjective_thm P hp3) (levelRestrictionSurjective_thm P hp3) n)) (baseTaylorMap P f)

def levelTaylorDataOfOdd (P : discreteValuedGaloisData p Cp G) (hp3 : 3 ≤ p) (hT : scaledLogTaylorFormula p Cp)
    (hJ : taylorSectionCompatible P hp3) :
    levelTaylorData P (levelRestrictionInjective_thm P hp3) (levelRestrictionSurjective_thm P hp3) where
  tau := fun n _ => levelTaylorRestrict P n
  tau_mem := fun n _ x I => levelTaylorRestrict_mem P n x I
  tau_const := fun n _ x => levelTaylorRestrict_const P n x
  tau_bound := fun n _ x I => by
    refine le_of_le_of_eq (levelTaylorMap_bound_of P hp3 hT n (levelRestrictionNormLower_thm P hp3 n) x.1 x.2 I) ?_
    exact congrArg (fun k => (levelRadius p n)⁻¹ ^ k * (rankOneBase P).snorm (x : (rankOneBase P).Ainf))
      (multiIndexTotalDegree_fin_one I).symm
  tau_j := fun n _ f => hJ n f
  tau_i := fun m n _ _ hmn x => levelTaylorMap_change_of_level P m n hmn x

def kummerDataOfOdd (P : discreteValuedGaloisData p Cp G) (hp3 : 3 ≤ p) (hT : scaledLogTaylorFormula p Cp)
    (hJ : taylorSectionCompatible P hp3) : rankOneKummerData P :=
  kummerDataOfSections P (levelRestrictionInjective_thm P hp3) (levelRestrictionSurjective_thm P hp3) (levelRestrictionNormLower_thm P hp3)
    (levelTaylorDataOfOdd P hp3 hT hJ)

def leafSectionDataOfOdd (P : discreteValuedGaloisData p Cp G) (hp3 : 3 ≤ p) (hT : scaledLogTaylorFormula p Cp)
    (hJ : taylorSectionCompatible P hp3) : leafSectionData P (kummerDataOfOdd P hp3 hT hJ) :=
  leafSectionDataOfSections P hp3 (levelRestrictionInjective_thm P hp3) (levelRestrictionSurjective_thm P hp3) (levelRestrictionNormLower_thm P hp3)
    (levelTaylorDataOfOdd P hp3 hT hJ)

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness
