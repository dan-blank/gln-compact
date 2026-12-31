import Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeTori.Statement
import Functoriality.SmallRank.Adeles.ThetaSums.MinimalVectorMajorants
import Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
import Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
import Functoriality.SmallRank.NumberFields.PlacesInExtensions.Basic
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂ jG)
open RankinSelbergTheory (G AdelicRowVector ArchimedeanRowVector μV rv)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
def Theta : Prop := ∀ (k L : Fld) [NumberField k] [NumberField L] (h : k ≤ L) (n : ℕ), k.relfinrank L = n → 0 < n →
  (∀ (B : Finset (AutomorphicTensorProduct.Pl k)) (N : ℝ), ∃ v ∉ B, SplitIn h v ∧ N < SymplecticTransfer.qv v) ∧ (∀ v, SplitIn h v → Nonempty (Fin n ≃ ov h v)) ∧
  ∀ (S : Finset (AutomorphicTensorProduct.Pl k)) (e : ∀ v : S, Fin n ≃ ov h v.1) (O : ∀ v : AutomorphicTensorProduct.Pl k, Set (Fin n → Fv k v)), S.Nonempty →
    (∀ v ∈ S, SplitIn h v ∧ IsOpen (O v) ∧ (O v).Nonempty ∧ ∀ l ∈ O v, Function.Injective l) → ∃ (θ : Lˣ) (γ : SquareMatrix₅ k n),
      Irreducible γ.charpoly ∧ γ.charpoly.eval₂ (incl h) θ.val = 0 ∧ γ.det ≠ 0 ∧
      ∀ v : S, (fun i => (nP h v.1 (e v i) (Units.map (algebraMap L (Fv L (e v i).1)).toMonoidHom θ)).val) ∈ O v.1
end CyclicBaseChange.E
end
end
