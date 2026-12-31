import Functoriality.SmallRank.Assembly.CMFields.FromComparisonTheorem
import Functoriality.SmallRank.EllipticCurves.AuxiliaryCurves.TwoTorsionFamily
import Functoriality.SmallRank.Assembly.LiftingOverCMFields.Main
import Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.SimultaneousAvoidance
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCM.AutomaticGenericity
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCM.CyclotomicDeterminant
section
namespace ModularityOverCMFields
theorem fontaineMazur_of_vanishing (v : MiddleDegreeVanishing.Van) : WithoutGenericity.FontaineMazurCrystallineCMSplit ∧ FontaineMazurWithoutRamanujan ∧ ModularityLiftingWithoutRamanujan ∧ CrystallineAutomorphyCMField.Main ∧ OrdinaryModularityCMField.Main ∧ (U.FontaineLaffailleInertialCharsUnram → WithoutGenericity.FontaineMazurGL2CMUnramified) := by
  obtain ⟨h, g, s, -, u, w, -⟩ := DerivedPatching.lifting_local_global_galois_rep_all_hold v
  have f := U.fontaineMazur_of_lifting h g s u w
  exact ⟨f.1, U.fontaineMazurCM_of_lifting h g s u w, U.modLift0 s, f.2.1, f.2.2, U.fontaineMazurGL2CMUnramified_of_lifting h g u w⟩
end ModularityOverCMFields
end
section
namespace ModularityOverCMFields
theorem freeOfVan (v : MiddleDegreeVanishing.Van) : FontaineMazurOrdinaryCMNoGenericity ∧ ModularityLiftingOrdinaryNoGenericity ∧ WeightZeroGaloisRepCM ∧ (U.FontaineLaffailleInertialCharsUnram → WithoutGenericity.FontaineMazurCrystallineCMNoGenericity) := by
  obtain ⟨h, g, s, -, u, w, f⟩ := DerivedPatching.lifting_local_global_galois_rep_all_hold v
  have t := U.torElOf TotallyRealModularity.inertia_preserves_SL2_holds
  obtain ⟨a, b, c⟩ := (U.freeOf RamanujanSelberg.up).2 (U.genFreeOf t TotallyRealModularity.mdlEx)
  exact ⟨a (U.fontaineMazurCM_of_lifting h g s u w), b (U.modLift0 s), c (galCMOf f),
    fun x => (U.freeOf RamanujanSelberg.up).1 (U.genAutoOf t) (U.fontaineMazurUnram_of_lifting False h g (U.liftOf.2.2.2 u) w x)⟩
end ModularityOverCMFields
end
