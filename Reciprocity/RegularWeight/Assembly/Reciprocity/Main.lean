import Reciprocity.RegularWeight.Assembly.Reciprocity.WeightStatements
import Reciprocity.RegularWeight.Assembly.Reciprocity.ConditionalStatements
import Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.PolarisedCase
import Reciprocity.RegularWeight.Assembly.RegularAlgebraic.Irreducibility
import Reciprocity.RegularWeight.Statements.EndStatements.Reciprocity
section
namespace ReciprocityAssembly
open RegularReciprocity RegularReciprocity.St
theorem r2 : ((∀ k, FontaineMazurIrreducible k) ∧ GaloisRepresentationIrreducible ∧ GaloisRepresentationGeometric .pst ∧ GaloisRepresentationGeometric .dR ∧ RegularGlobalReciprocity .pst ∧ RegularGlobalReciprocity .dR ∧ ReciprocityBijection .pst ∧ ReciprocityBijection .dR ∧ AutomorphyPotCrystalline ∧ PotCrystallineBijection ∧
      ∀ k, PureHodgeTateWeights k ∧ OddSign k ∧ OddTwo k ∧ LocalGlobal₂.OddCases k) ∧
    (CrystallineFrobeniusMatch ∧ CrystallineFrobeniusUnramifiedOverP ∧ LocalGlobalSemisimpleAtP) ∧
    ((∀ k, RegularReciprocityRestated.L4 k ∧ RegularReciprocityRestated.RegularFontaineMazur k) ∧ RegularReciprocityRestated.L3irr ∧ RegularReciprocityRestated.L3geo .dR) ∧
    ((L1 ∧ FontaineMazurPotSemistableCases ∧ FontaineMazurDeRhamCases ∧ GaloisRepExistsConjUnramified ∧ GaloisRepExistsAlmostEverywhere ∧ FontaineMazurPureWeights .pcr ∧ FontaineMazurPureWeights .pst ∧ FontaineMazurPureWeights .dR ∧ FontaineMazurSymmetricMonodromy ∧ GaloisRepresentationCrystalline ∧ GaloisRepPotSemistable ∧
      GaloisRepresentationRankTwo .pst ∧ GaloisRepresentationRankTwo .dR ∧ GaloisRepresentationPolarised .pst ∧ GaloisRepresentationPolarised .dR ∧ LocalGlobalMonodromyZero ∧ LocalComponentsWellDefined ∧ GaloisRepresentationUnique ∧ StrongMultiplicityOneForAttached) ∧ PadicMonodromyTheorem ∧
      (∀ k, FontaineMazurTotallyRealSymmetric k) ∧ (∀ k, FontaineMazurPrimeRank k) ∧ ∀ k, FontaineMazurGL2TotallyReal k) :=
  ⟨RegularReciprocity.Top.main weight, RegularReciprocity.Top.atP weight a2all.2.1, RegularReciprocity.Top.restated_reciprocity_statements weight, r1b⟩
end ReciprocityAssembly
end
section
namespace ReciprocityAssembly
open RegularReciprocity RegularReciprocity.St
theorem polIw (a : EichlerShimuraIwahori.V.IwahoriEichlerShimuraPackage) (s : EichlerShimuraIwahori.J.ShVarI) : EichlerShimuraIwahori.CharpolyFrobeniusIwahori :=
  EichlerShimuraIwahori.charpolyFrobeniusIwahori_of_eichlerShimura (EichlerShimuraIwahori.eichlerShimuraIwahori_of_iwahoriModels a s) (EichlerShimuraIwahori.approximantIrreducible_of (RegularReciprocity.Top.irr weight)) NonPolarizableAndCovers.Top.geoPol
theorem away (a : EichlerShimuraIwahori.V.IwahoriEichlerShimuraPackage) (s : EichlerShimuraIwahori.J.ShVarI) : LocalGlobalSemisimple ∧ LocalGlobalFull ∧ GaloisRepresentationExists ∧ ∀ k, ReciprocityAtAllUnramified k ∧ FontaineMazurExactUnramified k :=
  RegularReciprocity.Top.away weight (polIw a s)
theorem atP (y : SemistableCompatibility.Z.PotentialAutomorphyLifting) : LocalGlobalFullAtP := RegularReciprocity.Top.localGlobal_full_at_p weight a2all.2.1 y
end ReciprocityAssembly
end
section
namespace RegularReciprocity.Top
open RegularReciprocity.St
theorem reciprocity : RegularReciprocity.St.Reciprocity := by
  obtain ⟨⟨l4, irr, g1, g2, h1, h2, b1, b2, cr, bcr, odd⟩, ⟨c1, c2, sp⟩, -,
    ⟨l1, l2, l2', cc, ae, -, -, -, sym, cris, pst, t1, t2, p1, p2, zero, san, ug, ua⟩, mono, re, pr, two⟩ := ReciprocityAssembly.r2
  exact ⟨⟨h2, h1, b2, b1, cr, bcr⟩, ⟨l4, cc, ae, irr, g1, g2, cris, ug, ua⟩, odd, ⟨c1, c2, sp, zero, san⟩,
    ⟨l1, l2, l2', sym, fun k => ⟨ReciprocityAssembly.l4pureAll k, re k, pr k, two k⟩, pst, t1, t2, p1, p2⟩, mono⟩
end RegularReciprocity.Top
end
