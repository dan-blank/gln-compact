import Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.VoronoiTateStatement
import Functoriality.SmallRank.LFunctions.TensorProduct.StrongMultiplicityOne
import Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.SatakeParameters
import Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
section
variable {k L : Fld} [NumberField k] [NumberField L]
def ovS (h : k ≤ L) (S : Finset (AutomorphicTensorProduct.Pl k)) : Finset (AutomorphicTensorProduct.Pl L) := S.biUnion (ov h)
def Mat (C' : UnitaryIdeleCharacterPair L) (S : Finset (AutomorphicTensorProduct.Pl L)) (A : Isob L) : Prop := AutomorphicTensorProduct.Unit A ∧ rank A = 2 ∧ ∀ w ∉ S, SphI A w ∧
  satI A w = {(C'.χ₁ (localIdeleEmbedding₂ w (SymplecticTransfer.unif w)) : ℂ), (C'.χ₂ (localIdeleEmbedding₂ w (SymplecticTransfer.unif w)) : ℂ)}
end
def Ext (P : ∀ (k L : Fld) [NumberField k] [NumberField L] [IsTotallyComplex k], k ≤ L → Prop) : Prop :=
  ∀ (k L : Fld) [NumberField k] [NumberField L] [IsTotallyComplex k] (h : k ≤ L), P k L h
end CyclicBaseChange.E
end
end
