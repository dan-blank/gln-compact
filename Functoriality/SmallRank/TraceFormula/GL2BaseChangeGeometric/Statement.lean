import Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.Statement
import Functoriality.SmallRank.Adeles.ThetaSums.MinimalVectorMajorants
import Functoriality.SmallRank.MeasureTheory.QuotientMeasures.FundamentalDomains
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT Lev wt em)
section defs
variable {K : Type} [Field K] [NumberField K] {j k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {v : Pl K}
def IsSchwartzBruhatWithBounds (L m N : ℕ) (M : ℝ) (Φ : AdelicRowVector K ι → ℂ) : Prop := (∀ p, Φ p ≠ 0 → Lev L p) ∧
  (∀ a b (c : ι → FiniteAdeles₄ K), (∀ i, c i ∈ IntegralFiniteAdeles₃ K) → Φ (jn a fun i => b i + L * c i) = Φ (jn a b)) ∧
  (∀ b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun a => Φ (jn a b)) ∧
  ∀ i ≤ m, ∀ a b, ‖iteratedFDeriv ℝ i (fun a => Φ (jn a b)) a‖ ≤ M * (1 + ‖a‖) ^ (-(N : ℝ))
instance (priority := high) measurableSpace_localGL (n : ℕ) : MeasurableSpace (GLv (Fin n) v) := borel _
instance borelSpace_localGL (n : ℕ) : BorelSpace (GLv (Fin n) v) := ⟨rfl⟩
instance yT0 : TopologicalSpace (G K k × AdelicRowVector K (Fin k) × AdelicRowVector K (Fin k)) := instTopologicalSpaceProd
instance yT : TopologicalSpace (Y (G K k) (AdelicRowVector K (Fin k))) := instTopologicalSpaceProd
def Fam (S' : Finset (Pl K)) (F : Y (G K k) (AdelicRowVector K (Fin k)) → ℂ) : Prop := Continuous F ∧ ∃ (Ψ : G K k → X (AdeleRingProduct K) k → ℂ) (Ω : Set (G K k)) (L : ℕ),
  IsCompact Ω ∧ 0 < L ∧ Continuous (Function.uncurry Ψ) ∧ (∀ B ∉ Ω, Ψ B = 0) ∧ (∀ m N, ∃ M, ∀ B, IsSchwartzBruhatWithBounds L m N M (Ψ B)) ∧
  ∀ B g x y, F (g * B, B, x, adelicMatrixHom₂ B⁻¹ *ᵥ y) = if UnS S' g then Ψ B (mk (adelicMatrixHom₂ g) x y) else 0
end defs
end CyclicBaseChange.E
end
end
section
open Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace CyclicBaseChange.E.GeometricSideTranspose
open SymplecticTransfer (UniT supA)
variable {A B : Type} [CommRing A] [CommRing B] {j : ℕ}
def bm (M : Matrix (Fin j) (Fin j) A) (x y : Fin j → A) (t : A) : Matrix (Fin (j + 1)) (Fin (j + 1)) A :=
  of fun r s => Fin.lastCases (motive := fun _ => A) (Fin.lastCases (motive := fun _ => A) t (fun s => y s) s)
    (fun r => Fin.lastCases (motive := fun _ => A) (x r) (fun s => M r s) s) r
section
variable (M M' : Matrix (Fin j) (Fin j) A) (x y x' y' : Fin j → A) (t t' : A)
@[simp] theorem borderedMatrix_castSucc_castSucc₂ (r s) : bm M x y t (Fin.castSucc r) (Fin.castSucc s) = M r s := by simp [bm]
@[simp] theorem borderedMatrix_castSucc_last₂ (r) : bm M x y t (Fin.castSucc r) (Fin.last j) = x r := by simp [bm]
@[simp] theorem borderedMatrix_last_castSucc₂ (s) : bm M x y t (Fin.last j) (Fin.castSucc s) = y s := by simp [bm]
@[simp] theorem borderedMatrix_last_last₂ : bm M x y t (Fin.last j) (Fin.last j) = t := by simp [bm]
end
@[simp] theorem eL_last : eL A (j + 1) (Fin.last j) = 1 := by simp [eL]
@[simp] theorem eL_castSucc (r : Fin j) : eL A (j + 1) r.castSucc = 0 := by simp [eL, r.2.ne]
end CyclicBaseChange.E.GeometricSideTranspose
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.GeometricSideSumBound
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi AdelicColumnRadical ColumnRadicalFundamentalDomain νV qV sA psK)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT Lev wt em)
variable {K : Type} [Field K] [NumberField K] {j : ℕ}
instance gFC : FirstCountableTopology (G K j) := @TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _ _ AutomorphicRepresentationsGL.secondCountable_adelic_group
instance vFC : FirstCountableTopology (AdelicColumnRadical j K 1) :=
  (Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal : Topology.IsInducing fun n : AdelicColumnRadical j K 1 => n.1.1).firstCountableTopology
variable {Φ Φ' : X (AdeleRingProduct K) j → ℂ} {b : GL (Fin j) K → ℂ}
instance mCt : Countable (Matrix (Fin j) (Fin j) K) := inferInstanceAs (Countable (Fin j → Fin j → K))
instance countable_generalLinearGroup₂ : Countable (GL (Fin j) K) := Units.val_injective.countable
end CyclicBaseChange.E.GeometricSideSumBound
end
end
