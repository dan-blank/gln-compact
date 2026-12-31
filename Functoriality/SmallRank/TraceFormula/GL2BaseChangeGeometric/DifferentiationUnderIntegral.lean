import Mathlib
import Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.SectionFormula
import Functoriality.SmallRank.MeasureTheory.QuotientMeasures.MatrixLebesgueMeasure
import Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.Defs
import Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.Statement
import Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.SchwartzBruhatFinitePlaces
import Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.IntegrableWeight
import Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.OrbitalIntegrals
import Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.MeasureTheory
import Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.Oscillation
import Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.ArchimedeanTestFunctions
import Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.ProductFunctions
import Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.LatticeSumBounds
import Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.OrbitInvolution
import Functoriality.SmallRank.TraceFormula.GL2BaseChangeMonomial.GeneralisedLifts
import Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.Main
import Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.Main
import Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.CuspidalAlongTowers
import Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.Main
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
section
open Matrix Filter Topology MeasureTheory Set
open scoped ENNReal Pointwise NumberField
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.OrbitalIntegralDescent
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct jG adelicMatrixHom₂ tG)
open AutomorphicRepresentationsGL (RP CP FiniteAdeles₄ ev GA IntegralFiniteAdeles₃)
open RankinSelbergTheory (G em)
open RankinSelbergTheory.GodementJacquetTestFunction₂ (PullbackDensityMeasure haar_of archimedeanMatrixOf isOpenEmbedding_vI inverseDetDensityGL continuous_archimedeanJacobian zero_lt_jI archimedeanJacobian_mul LA measurable_LA LA_vI_eq_vI_mul archimedeanLeftMul_inv_cancel hJ mW InfinitePlaceMatrixSpace RR)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
instance lgI : SimpleTraceFormula.LG (RankinSelbergTheory.ArchimedeanGL₃ K n) := { toBorelSpace := inferInstance }
end CyclicBaseChange.E.OrbitalIntegralDescent
end
end
section
open Matrix Filter Topology MeasureTheory Set
open scoped ENNReal Pointwise NumberField
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.OrbitalIntegralDescent
open AutomorphicRepresentationsGL (RP CP FiniteAdeles₄ ev GA IntegralFiniteAdeles₃)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
variable {K : Type} [Field K] [NumberField K] {j : ℕ} {v : Pl K}
instance lgV (v : Pl K) (n : ℕ) : SimpleTraceFormula.LG (GLv (Fin n) v) := SimpleTraceFormula.Soft.locallyCompactGroup_localGL v
def mV (v : Pl K) (n : ℕ) : Measure (GLv (Fin n) v) := Measure.haar
instance (n : ℕ) : (mV v n).IsHaarMeasure := by unfold mV; infer_instance
def localSectionMeasure (v : Pl K) (j : ℕ) : Measure (GLv (Fin (j + 1)) v) := (mV v (j + 1)).restrict (FinitePlaceCutoffSet v j)
def m0 (v : Pl K) (j : ℕ) : Measure (GLv (Fin j) v) := Measure.haarMeasure
  ⟨⟨(SymplecticTransfer.IntegralGLSubgroup v (Fin j) : Set (GLv (Fin j) v))⁻¹, SymplecticTransfer.integralGLSubgroup_compact.inv⟩, by
    rw [(SymplecticTransfer.integralGLSubgroup_open.inv).interior_eq]; exact ⟨1, by simp⟩⟩
instance : (m0 v j).IsHaarMeasure := by unfold m0; infer_instance
end CyclicBaseChange.E.OrbitalIntegralDescent
end
end
section
open Matrix Filter Topology MeasureTheory Set
open scoped ENNReal Pointwise NumberField
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.OrbitalIntegralDescent
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct jG adelicMatrixHom₂ tG)
open AutomorphicRepresentationsGL (RP CP FiniteAdeles₄ ev GA IntegralFiniteAdeles₃)
open RankinSelbergTheory (G em)
variable {K : Type} [Field K] [NumberField K] {j : ℕ}
def HasDenominator₂ (N : ℕ) (x : FiniteAdeles₄ K) : Prop := (N : FiniteAdeles₄ K) * x ∈ IntegralFiniteAdeles₃ K
def MemFractionalLattice (L E : ℕ) (x : FiniteAdeles₄ K) : Prop := ∃ y, x = (L : FiniteAdeles₄ K) * y ∧ (E : FiniteAdeles₄ K) * y ∈ IntegralFiniteAdeles₃ K
theorem HasDenominator₂.mono {N M : ℕ} {x : FiniteAdeles₄ K} (h : HasDenominator₂ N x) (d : N ∣ M) : HasDenominator₂ M x := by
  obtain ⟨c, rfl⟩ := d
  have : ((N * c : ℕ) : FiniteAdeles₄ K) * x = (c : FiniteAdeles₄ K) * ((N : FiniteAdeles₄ K) * x) := by push_cast; ring
  unfold HasDenominator₂; rw [this]; exact mul_mem (natCast_mem _ c) h
theorem HasDenominator₂.mul {N M : ℕ} {x y : FiniteAdeles₄ K} (h : HasDenominator₂ N x) (h' : HasDenominator₂ M y) : HasDenominator₂ (N * M) (x * y) := by
  have : ((N * M : ℕ) : FiniteAdeles₄ K) * (x * y) = ((N : FiniteAdeles₄ K) * x) * ((M : FiniteAdeles₄ K) * y) := by push_cast; ring
  unfold HasDenominator₂; rw [this]; exact mul_mem h h'
theorem HasDenominator₂.add {N : ℕ} {x y : FiniteAdeles₄ K} (h : HasDenominator₂ N x) (h' : HasDenominator₂ N y) : HasDenominator₂ N (x + y) := by
  unfold HasDenominator₂; rw [mul_add]; exact add_mem h h'
theorem HasDenominator₂.sub {N : ℕ} {x y : FiniteAdeles₄ K} (h : HasDenominator₂ N x) (h' : HasDenominator₂ N y) : HasDenominator₂ N (x - y) := by
  unfold HasDenominator₂; rw [mul_sub]; exact sub_mem h h'
theorem HasDenominator₂.sum {ι : Type} {N : ℕ} (s : Finset ι) {f : ι → FiniteAdeles₄ K} (h : ∀ i ∈ s, HasDenominator₂ N (f i)) : HasDenominator₂ N (∑ i ∈ s, f i) := by
  unfold HasDenominator₂; rw [Finset.mul_sum]; exact sum_mem h
theorem dn_one {x : FiniteAdeles₄ K} (h : x ∈ IntegralFiniteAdeles₃ K) : HasDenominator₂ 1 x := by unfold HasDenominator₂; simpa using h
theorem HasDenominator₂.int {N : ℕ} {x : FiniteAdeles₄ K} (h : x ∈ IntegralFiniteAdeles₃ K) : HasDenominator₂ N x := (dn_one h).mono (one_dvd _)
theorem MemFractionalLattice.zero (L E : ℕ) : MemFractionalLattice (K := K) L E 0 := ⟨0, by simp, by simp⟩
theorem MemFractionalLattice.add {L E : ℕ} {x y : FiniteAdeles₄ K} (h : MemFractionalLattice L E x) (h' : MemFractionalLattice L E y) : MemFractionalLattice L E (x + y) := by
  obtain ⟨a, rfl, ha⟩ := h; obtain ⟨b, rfl, hb⟩ := h'
  exact ⟨a + b, by ring, by rw [mul_add]; exact add_mem ha hb⟩
theorem MemFractionalLattice.mono {L E M : ℕ} {x : FiniteAdeles₄ K} (h : MemFractionalLattice L E x) (d : E ∣ M) : MemFractionalLattice L M x := by
  obtain ⟨a, rfl, ha⟩ := h
  exact ⟨a, rfl, HasDenominator₂.mono (N := E) ha d⟩
theorem MemFractionalLattice.sum {ι : Type} {L E : ℕ} (s : Finset ι) {f : ι → FiniteAdeles₄ K} (h : ∀ i ∈ s, MemFractionalLattice L E (f i)) : MemFractionalLattice L E (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MemFractionalLattice.zero L E
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
end CyclicBaseChange.E.OrbitalIntegralDescent
end
end
section
open Matrix Filter Topology MeasureTheory Set
open scoped ENNReal Pointwise NumberField Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.OrbitalIntegralDescent
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct jG adelicMatrixHom₂ tG)
open AutomorphicRepresentationsGL (RP CP FiniteAdeles₄ ev GA IntegralFiniteAdeles₃)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open RankinSelbergTheory (G em Lev wt)
open SimpleTraceFormula (cp FiniteAdelicGLAwayFrom₂ LG)
section gen
instance lg_prod₂ {A B : Type} [Group A] [TopologicalSpace A] [MeasurableSpace A] [LG A] [Group B] [TopologicalSpace B] [MeasurableSpace B] [LG B] :
    LG (A × B) := { toBorelSpace := Prod.borelSpace }
instance lgPi {ι : Type} [Fintype ι] {A : ι → Type} [∀ i, Group (A i)] [∀ i, TopologicalSpace (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, LG (A i)] :
    LG (∀ i, A i) := { toBorelSpace := Pi.borelSpace }
theorem prod_haar {A B : Type} [Group A] [TopologicalSpace A] [MeasurableSpace A] [LG A] [Group B] [TopologicalSpace B] [MeasurableSpace B] [LG B]
    (m : Measure A) [m.IsHaarMeasure] (m' : Measure B) [m'.IsHaarMeasure] : (m.prod m').IsHaarMeasure := by
  have := sfinite_of_isHaarMeasure m; have := sfinite_of_isHaarMeasure m'; infer_instance
theorem pi_haar {ι : Type} [Fintype ι] {A : ι → Type} [∀ i, Group (A i)] [∀ i, TopologicalSpace (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, LG (A i)]
    (m : ∀ i, Measure (A i)) [∀ i, (m i).IsHaarMeasure] : (Measure.pi m).IsHaarMeasure := by
  have := fun i => sigmaFinite_of_isHaarMeasure (m i); infer_instance
end gen
variable {K : Type} [Field K] [NumberField K] {j n : ℕ} {S : Finset (Pl K)}
instance mFi (n : ℕ) : MeasurableSpace (RankinSelbergTheory.GF K n) := borel _
instance lgF (n : ℕ) : LG (RankinSelbergTheory.GF K n) := SimpleTraceFormula.Soft.locallyCompactGroup_finiteAdelicGL
instance mSi (n : ℕ) (S : Finset (Pl K)) : MeasurableSpace (FiniteAdelicGLAwayFrom₂ n S) := borel _
instance lgS (n : ℕ) (S : Finset (Pl K)) : LG (FiniteAdelicGLAwayFrom₂ n S) := SimpleTraceFormula.Soft.locallyCompactGroup_glAwayFromS S
instance nontrivial_finiteAdeles : Nontrivial (FiniteAdeles₄ K) := by
  obtain ⟨v⟩ : Nonempty (AdelicSymplecticBasics.Pl K) := by
    obtain ⟨P, hP⟩ := Ideal.exists_maximal (𝓞 K)
    exact ⟨⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (NumberField.RingOfIntegers.not_isField K)⟩⟩
  exact (ev v).domain_nontrivial
end CyclicBaseChange.E.OrbitalIntegralDescent
end
end
section
open Matrix Filter Topology MeasureTheory Set
open scoped ENNReal Pointwise NumberField Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.OrbitalIntegralDescent
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct jG adelicMatrixHom₂ tG)
open AutomorphicRepresentationsGL (RP CP FiniteAdeles₄ ev GA IntegralFiniteAdeles₃)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open RankinSelbergTheory (G em Lev wt)
open SimpleTraceFormula (cp FiniteAdelicGLAwayFrom₂ LG)
variable {K : Type} [Field K] [NumberField K] {j : ℕ} {S : Finset (Pl K)}
abbrev GLAwayFromPlaces (K : Type) [Field K] [NumberField K] (j : ℕ) (S : Finset (Pl K)) := RankinSelbergTheory.ArchimedeanGL₃ K (j + 1) × FiniteAdelicGLAwayFrom₂ (j + 1) S
abbrev GLAtPlaces (j : ℕ) (S : Finset (Pl K)) := ∀ v : S, GLv (Fin (j + 1)) v.1
def AwayCutoffSet (K : Type) [Field K] [NumberField K] (j : ℕ) (S : Finset (Pl K)) : Set (GLAwayFromPlaces K j S) :=
  {y | (∀ w, y.1.1 w ∈ ArchimedeanCutoffSet ℝ j) ∧ (∀ w, y.1.2 w ∈ ArchimedeanCutoffSet ℂ j) ∧ ∀ v ∉ S, cp v y.2.1 ∈ FinitePlaceCutoffSet v j}
variable (K j S) in
def mA : Measure (GLAwayFromPlaces K j S) := (Measure.haar).prod Measure.haar
variable (j S) in
def mB : Measure (GLAtPlaces (K := K) j S) := Measure.pi fun v : S => mV v.1 (j + 1)
instance : (mA K j S).IsHaarMeasure := prod_haar _ _
instance sgV {v : Pl K} {n : ℕ} : SigmaFinite (mV v n) := sigmaFinite_of_isHaarMeasure _
instance : (mB (K := K) j S).IsHaarMeasure := pi_haar _
instance sgN {v : Pl K} : SigmaFinite (localSectionMeasure v j) := by unfold localSectionMeasure; infer_instance
instance sfA : SFinite (mA K j S) := sfinite_of_isHaarMeasure _
instance sfB : SFinite (mB (K := K) j S) := sfinite_of_isHaarMeasure _
variable (K j S) in
def nuA : Measure (GLAwayFromPlaces K j S) := (mA K j S).restrict (AwayCutoffSet K j S)
variable (j S) in
def productSectionMeasure : Measure (GLAtPlaces (K := K) j S) := Measure.pi fun v : S => localSectionMeasure v.1 j
instance : SFinite (nuA K j S) := by unfold nuA; infer_instance
instance : SFinite (productSectionMeasure (K := K) j S) := by unfold productSectionMeasure; infer_instance
end CyclicBaseChange.E.OrbitalIntegralDescent
end
end
