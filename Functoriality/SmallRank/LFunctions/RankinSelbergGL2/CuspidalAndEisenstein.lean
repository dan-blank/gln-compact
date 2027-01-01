import Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.MirabolicUnfolding
import Functoriality.SmallRank.LFunctions.RankinSelberg.EqualRankStatements
import Functoriality.SmallRank.LFunctions.RankinSelberg.EqualRankStatements
import Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
import Functoriality.SmallRank.LFunctions.EulerProducts.AdditiveEulerProduct
import Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.InverseTranspose
import Functoriality.SmallRank.LFunctions.LocalRankinSelberg.GammaMultiplicativity
import Functoriality.SmallRank.LFunctions.RankinSelberg.FunctionalEquation
import Functoriality.SmallRank.LFunctions.RankinSelbergLocal.TestVectors
section
open NumberField Matrix MeasureTheory Filter Topology Finset
open scoped ComplexConjugate
noncomputable section
namespace RankinSelbergTheory.GlobalIntegralRelations
open SymplecticTransfer LocalHarmonicAnalysis AutomorphicRepresentationsGL LocalHarmonicAnalysis.StrongMultiplicityOne₂ RankinSelbergTheory.C4 Polynomial
open AutomorphicComparison (GLv Rp)
open AutomorphicRepresentationsGL.Loc (cp)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
open Classical in
def CuspidalEisensteinData.ext {π : Cusp K (Fin n)} {π' : Cusp K (Fin m)} (D : Dat π π') (T : Finset (Pl K)) : Dat π π' where
  S := D.S ∪ T
  α := D.α
  β := D.β
  C := D.C
  W := D.W
  W' := D.W'
  g := D.g
  g' := D.g'
  u v h := D.u v (Finset.notMem_union.1 h).1
  h v h := D.h v (Finset.notMem_union.1 h).1
  h' v h := D.h' v (Finset.notMem_union.1 h).1
  b v h := D.b v (Finset.notMem_union.1 h).1
  b' v h := D.b' v (Finset.notMem_union.1 h).1
  w v h := D.w v (Finset.notMem_union.1 h).1
  w' v h := D.w' v (Finset.notMem_union.1 h).1
end RankinSelbergTheory.GlobalIntegralRelations
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
noncomputable section
namespace RankinSelbergTheory.GlobalIntegralRelations
open SymplecticTransfer LocalHarmonicAnalysis AutomorphicRepresentationsGL LocalHarmonicAnalysis.StrongMultiplicityOne₂ RankinSelbergTheory.C4 Polynomial
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR Xs residueCardNegPow_ne_zero poly_ev qc0 La quot_iff)
open AutomorphicComparison (GLv Rp)
variable {K : Type} [Field K] [NumberField K]
theorem quad_ne (c : ℂ) : (fun s : ℂ => (s - 1 - c) * (s - c)) ≠ 0 := fun e => by
  have := congrFun e (c + 2); simp only [Pi.zero_apply] at this; ring_nf at this; norm_num at this
end RankinSelbergTheory.GlobalIntegralRelations
end
end
