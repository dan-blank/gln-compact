import Functoriality.SmallRank.Assembly.CMFields.FromComparisonTheorem
import Functoriality.SmallRank.EllipticCurves.AuxiliaryCurves.TwoTorsionFamily
import Functoriality.SmallRank.Assembly.LiftingOverCMFields.Main
import Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.SimultaneousAvoidance
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCM.AutomaticGenericity
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCM.CyclotomicDeterminant
namespace ModularityOverCMFields
theorem fontaineMazur_of_vanishing (v : MiddleDegreeVanishing.Van) : ModularityLiftingWithoutRamanujan := by
  obtain ⟨-, -, s, -⟩ := DerivedPatching.lifting_local_global_galois_rep_all_hold v
  exact U.modLift0 s
end ModularityOverCMFields
namespace ModularityOverCMFields
theorem freeOfVan (v : MiddleDegreeVanishing.Van) : ModularityLiftingOrdinaryNoGenericity ∧ WeightZeroGaloisRepCM := by
  obtain ⟨-, -, s, f⟩ := DerivedPatching.lifting_local_global_galois_rep_all_hold v
  have t := U.torElOf TotallyRealModularity.inertia_preserves_SL2_holds
  obtain ⟨-, b, c⟩ := (U.freeOf RamanujanSelberg.up).2 (U.genFreeOf t TotallyRealModularity.mdlEx)
  exact ⟨b (U.modLift0 s), c (galCMOf f)⟩
end ModularityOverCMFields
