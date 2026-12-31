import Functoriality.SmallRank.LFunctions.DedekindConjecture.SimpleSupercuspidalType
import Functoriality.SmallRank.RealGroups.Capelli.Determinant
import Functoriality.SmallRank.RealGroups.Capelli.DifferentialOperators
import Functoriality.SmallRank.RealGroups.LanglandsClassification.Statement
import Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
import Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.LieDerivative
import Functoriality.SmallRank.LFunctions.RankinSelberg.Seminorms
import Functoriality.SmallRank.LFunctions.EulerProducts.AdditiveEulerProduct
import Functoriality.SmallRank.RealGroups.Capelli.Transport
import Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Functoriality.SmallRank.LFunctions.DedekindConjecture.LocalStatements
section
open Matrix
open scoped Classical ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace DedekindConjecture.WhittakerBoundedFamilies
open RamanujanSelberg RamanujanSelberg.CapelliOperatorCalculus AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
variable {n : ℕ}
open RamanujanSelberg.CapelliMultilinearExpansion UnitaryBaseChange.ChevalleyEilenbergAlgebra in
theorem central {A : Type} [Ring A] [Algebra ℂ A] {E : Fin n → Fin n → A} (hE : SatisfiesGLCommutationRelations E) (u : ℂ) (c d : Fin n) :
    E c d * RamanujanSelberg.capelliColumnDet E u = RamanujanSelberg.capelliColumnDet E u * E c d := by
  obtain ⟨e, ι, h0⟩ := exists_exterior_interior_matrices (σ := Fin n) (A := A)
  let s0 := u + ((n : ℂ) - 1) / 2
  have hx : ∀ y, algebraMap ℂ A (-s0) * y = y * algebraMap ℂ A (-s0) := fun y => Algebra.commutes _ y
  obtain ⟨C, hC⟩ := h0.exC hE hx 0
  have b := Md_sum_smul_Fm_eq_det_neg_smul h0 scal_hom hE s0 hC 1
  have c' : (fun k a => ∑ d, (1 : Matrix (Fin n) (Fin n) ℂ) k d • ShiftedColumnEntry E s0 k a d) = fun k a => ShiftedColumnEntry E s0 k a k := by
    funext k a; simp [Matrix.one_apply, ite_smul]
  rw [c'] at b
  rw [CapelliMultilinearExpansion.capelliColumnDet_eq_orderedColumnDet, b, mul_smul_comm, smul_mul_assoc, h0.central hE hx hC]
theorem columnDet_map {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (L : V →ₗ[ℂ] W)
    (E : Fin n → Fin n → Module.End ℂ V) (E' : Fin n → Fin n → Module.End ℂ W) (h : ∀ a b v, L (E a b v) = E' a b (L v))
    (u : ℂ) (v : V) : L (RamanujanSelberg.capelliColumnDet E u v) = RamanujanSelberg.capelliColumnDet E' u (L v) := by
  simp only [RamanujanSelberg.capelliColumnDet, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_zsmul]
  refine Finset.sum_congr rfl fun σ _ => congrArg _ ?_
  induction List.finRange n with
  | nil => rfl
  | cons b l ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, ← ih, LinearMap.add_apply, map_add, h]
    split_ifs <;> simp [Module.algebraMap_end_apply]
def wd (l : List (Fin n × Fin n)) : SmoothFunctionEnd ℝ n := (l.map fun p => (ElementaryMatrixOperator p.1 p.2 : SmoothFunctionEnd ℝ n)).prod
def ch (σ : ℝ) (u : RealGeneralLinearGroup n) : ℂ := Complex.exp ((σ * SymplecticTransfer.supA u.val : ℝ) * Complex.I)
def BoundedWhittakerFamilies (n : ℕ) (ι : Type) (σ : ℝ) (lam : Multiset ℂ) : Submodule ℂ (ι → Sm ℝ n) where
  carrier := {w | (∀ a u, RamanujanSelberg.capelliColumnDet (ElementaryMatrixOperator : Fin n → Fin n → SmoothFunctionEnd ℝ n) u (w a) = (lam.map (u + ·)).prod • w a) ∧
    (∀ a u g, SymplecticTransfer.UniT u → (w a).1 (u * g) = ch σ u * (w a).1 g) ∧ ∀ l, ∃ C, ∀ a g, ‖(wd l (w a)).1 g‖ ≤ C}
  add_mem' := by
    rintro v w ⟨v1, v2, v3⟩ ⟨w1, w2, w3⟩
    refine ⟨fun a u => by rw [Pi.add_apply, map_add, v1, w1, smul_add], fun a u g hu => ?_, fun l => ?_⟩
    · show (v a).1 _ + (w a).1 _ = _ * ((v a).1 _ + (w a).1 _)
      rw [v2 a u g hu, w2 a u g hu, mul_add]
    · obtain ⟨C, hC⟩ := v3 l
      obtain ⟨D, hD⟩ := w3 l
      refine ⟨C + D, fun a g => ?_⟩
      rw [Pi.add_apply, map_add]
      exact (norm_add_le _ _).trans (add_le_add (hC a g) (hD a g))
  zero_mem' := ⟨fun a u => by simp, fun a u g _ => by simp, fun l => ⟨0, fun a g => by simp⟩⟩
  smul_mem' := by
    rintro c w ⟨w1, w2, w3⟩
    refine ⟨fun a u => by rw [Pi.smul_apply, map_smul, w1, smul_comm], fun a u g hu => ?_, fun l => ?_⟩
    · show c * (w a).1 _ = _ * (c * (w a).1 _)
      rw [w2 a u g hu, mul_left_comm]
    · obtain ⟨D, hD⟩ := w3 l
      refine ⟨‖c‖ * D, fun a g => ?_⟩
      rw [Pi.smul_apply, map_smul]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hD a g) (norm_nonneg _))
variable {ι : Type} {σ : ℝ} {lam : Multiset ℂ}
def WhittakerFamilyType (n : ℕ) (ι : Type) (σ : ℝ) (lam : Multiset ℂ) : Type := BoundedWhittakerFamilies n ι σ lam
instance : AddCommGroup (WhittakerFamilyType n ι σ lam) := (BoundedWhittakerFamilies n ι σ lam).addCommGroup
instance : Module ℂ (WhittakerFamilyType n ι σ lam) := (BoundedWhittakerFamilies n ι σ lam).module
end DedekindConjecture.WhittakerBoundedFamilies
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set NormedSpace
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.WhittakerGaugeGlobal
open AutomorphicRepresentationsGL RankinSelbergTheory RankinSelbergTheory.A1 RankinSelbergTheory.S1
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter)
open RamanujanSelberg.CapelliAlongHomomorphism (op)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {φ ψ : G K n → ℂ}
def iX (w : RP K) (X : Matrix (Fin n) (Fin n) ℝ) : ArchimedeanMatrixAlgebra₂ K n := (Pi.single w X, 0)
theorem realEmbed_exp (w : RP K) (X : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    (jR (ι := Fin n) w (Matrix.isUnit_exp ((t : ℝ) • X)).unit) = ((eX (iX (K := K) w X) t, 1) : G K n) := by
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · funext v
    apply Units.ext
    by_cases h : v = w
    · subst h
      simp [jR, eX, iX, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL]
    · simp [jR, eX, iX, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL, h]
  · funext v
    apply Units.ext
    simp [jR, eX, iX, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL]
variable {χ : AddChar (AdeleRingProduct K) ℂ}
end DedekindConjecture.WhittakerGaugeGlobal
end
end
