import ZilberPink.Siegel.Assembly.Main
import ZilberPink.Siegel.ThetaHeightExplicit.Main
import ZilberPink.Khovanskii.Main
import ZilberPink.ModularCurvesEffective.Khovanskii.ChainBound.Part01
import ZilberPink.ModularCurvesEffective.Khovanskii.ChainBound.Part02
import ZilberPink.ModularCurvesEffective.Khovanskii.ModularCount
import ZilberPink.ModularEffective.Relations.LowCase
import ZilberPink.ModularEffective.Relations.Tree
import ZilberPink.ModularTori.Defs
import ZilberPink.Modular.Reduction.Arcs
import ZilberPink.ModularCurves.GeneralField.Specialisation
import ZilberPink.Tori.Lemmas
import ZilberPink.ModularEffective.Counting.Constants
import ZilberPink.ModularEffective.Counting.Descent
import ZilberPink.ModularEffective.Relations.Defs
import ZilberPink.SiegelEffective.OptimalSubvarieties.Main
import ZilberPink.SiegelEffective.ThetaConstantsClass.Main
import ZilberPink.SiegelEffective.EffectiveSizes.Main
import ZilberPink.SiegelEffective.EffectiveComplexity.Main
import ZilberPink.SiegelEffective.EffectiveHeightGeometry.Main
import ZilberPink.SiegelEffective.ThetaDerivatives.Jets
import ZilberPink.SiegelEffective.ThetaDerivatives.Moments

set_option autoImplicit false
namespace SiegelEffective.J
open SiegelZilberPink SiegelZilberPinkAssembly

theorem frame3 : MumfordTateComplexityBound.Frame :=
  ⟨complex_structure_properties_of_open ⟨⟩, rational_symplectic_action_properties_of_open ⟨⟩, lieAlgebra_lemma_3 ⟨⟩, lieAlgebra_lemma_4 ⟨⟩, lieAlgebra_lemma_5 ⟨⟩, lieAlgebra_lemma_6 ⟨⟩, lieAlgebra_lemma_7 ⟨⟩, lieAlgebra_lemma_8 ⟨⟩, lieAlgebra_lemma_9 ⟨⟩, lieAlgebra_lemma_10 ⟨⟩,
    specialDomainsAdmissible_of_open ⟨⟩, transportOfStructure_of_open ⟨⟩, size_lemma_1 ⟨⟩, size_lemma_3 ⟨⟩, size_lemma_4 ⟨⟩, size_lemma_5 ⟨⟩, size_lemma_8 ⟨⟩, reducedIntegralTensorBound_of_open ⟨⟩, base_of_open ⟨⟩,
    red_of_open ⟨⟩, galoisMarkingExists_of_open ⟨⟩, galoisMarkingInverse_of_open ⟨⟩, galoisMarkingComposition_of_open ⟨⟩, conj_of_open ⟨⟩⟩

end SiegelEffective.J
