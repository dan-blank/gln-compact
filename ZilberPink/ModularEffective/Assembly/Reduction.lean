import Mathlib
import ZilberPink.Khovanskii.Main
import ZilberPink.ModularCurvesEffective.Khovanskii.PolynomialChains
import ZilberPink.ModularCurvesEffective.Khovanskii.ChainBound.Part01
import ZilberPink.ModularCurvesEffective.Khovanskii.ChainBound.Part02
import ZilberPink.ModularCurvesEffective.Khovanskii.ChainBound.Part03
import ZilberPink.ModularCurvesEffective.Khovanskii.PullbackEstimate
import ZilberPink.ModularCurvesEffective.Khovanskii.ModularCount
import ZilberPink.ModularCurvesEffective.Khovanskii.CuspSizes
import ZilberPink.ModularEffective.Relations.LowCase
import ZilberPink.ModularEffective.Relations.Tree
import ZilberPink.ModularEffective.Germs.Rational
import ZilberPink.ModularEffective.Logarithms.Main
import ZilberPink.ModularEffective.Geometric.GenericPoint
import ZilberPink.ModularEffective.Geometric.BaseChange
import ZilberPink.ModularEffective.Counting.Constants
import ZilberPink.ModularEffective.Counting.Descent
import ZilberPink.ModularEffective.Counting.PilaWilkie
import ZilberPink.ModularEffective.Counting.Main
import ZilberPink.ModularEffective.Counting.IteratedBound
import ZilberPink.ModularEffective.Finiteness
import ZilberPink.ModularEffective.Complexity.DegreeBound
import ZilberPink.ModularEffective.Differential.Lemmas
import ZilberPink.ModularEffective.Differential.RamanujanDerivatives

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularEffective.Final

theorem leaves_of (wz : DifferentialDeformationProperty → RationalStatement → ModularLogarithms → EffectiveModularPolynomials → ZilberPinkAuxStatement) : Leaves :=
  ⟨rel_holds, lift_holds, effectiveDefinitionProperty_of_rel_of_lift, jet_holds, emb_holds, differentialDeformationProperty_of, tay_holds, rat_holds, log_holds, phi_holds, wz,
    C.weaklyOptimalDegreeBound_of_primeRelationsBaseChange C.primeRelationsBaseChange_holds, fork_holds, cst_holds, low_holds, cnt_holds, pw_of, fin_holds, acc_holds, k2_holds,
    core_true_of_accumulationSpecialization, k1_holds, o1_holds, tree_holds, largeGaloisOrbitBound_imp_complexityBound, top_of, num_of⟩

end ModularEffective.Final
