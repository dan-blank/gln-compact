import Functoriality.SmallRank.PadicGroups.SymplecticLocalCoefficients.Statement
import Functoriality.SmallRank.LFunctions.LocalRankinSelberg.GammaMultiplicativity
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.PadicGroups.CasselmanShalika.Main
import Functoriality.SmallRank.AutomorphicForms.SymplecticTransfer.WhittakerHeredity
import Functoriality.SmallRank.PadicGroups.SymplecticLocalCoefficients.CasselmanCriterion
section
open NumberField Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients₂
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 SymplecticTransfer.GeometricLemmaDoubleCoset WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.FourierJacobiUniqueness LocalHarmonicAnalysis.CasselmanShalikaSymplectic
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
variable {κ φ : Fv F v → ℂ} {ψ : AddChar (Fv F v) Circle}
variable {n : ℕ} [NeZero n] {a b : SymplecticIndex₂ n}
abbrev LocalSymplecticGroup (v : Pl F) (n : ℕ) := Sp n (Fv F v)
abbrev BB (v : Pl F) (n : ℕ) := parabolicSp v (lB n)
def dd (g : LocalSymplecticGroup v n) (c : SymplecticIndex₂ n) : Fv F v := g.val c c
def BorelPrincipalSeries (μ : (SymplecticIndex₂ n → Fv F v) → ℂ) : Submodule ℂ (LocalSymplecticGroup v n → ℂ) where
  carrier := {f | FSmooth f ∧ ∀ p ∈ BB v n, ∀ g, f (p * g) = μ (dd p) * f g}
  zero_mem' := ⟨FSmooth.zero, fun _ _ _ => by simp⟩
  add_mem' x y := ⟨x.1.add y.1, fun p hp g => by simp only [Pi.add_apply, x.2 p hp, y.2 p hp, mul_add]⟩
  smul_mem' c _ x := ⟨x.1.smul c, fun p hp g => by simp only [Pi.smul_apply, x.2 p hp, smul_eq_mul, mul_left_comm]⟩
variable {μ μ' : (SymplecticIndex₂ n → Fv F v) → ℂ} {f : LocalSymplecticGroup v n → ℂ}
end LocalCoefficients.SymplecticLocalCoefficients₂
end
end
section
open NumberField Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients₂
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 SymplecticTransfer.GeometricLemmaDoubleCoset WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.FourierJacobiUniqueness LocalHarmonicAnalysis.CasselmanShalikaSymplectic
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
variable {κ : Fv F v → ℂ} {ψ : AddChar (Fv F v) Circle} {n : ℕ} [NeZero n] {a b : SymplecticIndex₂ n}
  {μ μ' μ'' : (SymplecticIndex₂ n → Fv F v) → ℂ} {f : LocalSymplecticGroup v n → ℂ}
def ν1 (h : a ≠ b) : Measure (LocalSymplecticGroup v n) := (localFieldHaar v).map fun t => Sw h 1 * SymplecticRootElement h t
instance (h : a ≠ b) : SFinite (ν1 (v := v) h) := by unfold ν1; infer_instance
end LocalCoefficients.SymplecticLocalCoefficients₂
end
end
section
open NumberField Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients₂
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 SymplecticTransfer.GeometricLemmaDoubleCoset WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.FourierJacobiUniqueness LocalHarmonicAnalysis.CasselmanShalikaSymplectic
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
variable {ψ : AddChar (Fv F v) Circle} {n : ℕ} [NeZero n] {a b : SymplecticIndex₂ n}
  {μ μ' μ'' : (SymplecticIndex₂ n → Fv F v) → ℂ} {f : LocalSymplecticGroup v n → ℂ} {ν ν' : Measure (LocalSymplecticGroup v n)} {γ γ' : ℂ}
omit [NeZero n]
abbrev SymplecticFormMatrix (v : Pl F) (n : ℕ) := Matrix.J (Fin n) (Fv F v)
def SymmetricTransvectionMatrix (x y : SymplecticIndex₂ n → Fv F v) : Matrix (SymplecticIndex₂ n) (SymplecticIndex₂ n) (Fv F v) := 1 + vecMulVec (SymplecticFormMatrix v n *ᵥ x) y + vecMulVec (SymplecticFormMatrix v n *ᵥ y) x
theorem dotProduct_symplecticFormMatrix_single (x : SymplecticIndex₂ n → Fv F v) (c : SymplecticIndex₂ n) : x ⬝ᵥ SymplecticFormMatrix v n *ᵥ Pi.single c 1 = sg _ c * x c.swap := by
  rw [symplecticForm_antisymm₅, single_dotProduct, J_vec]; ring
def TT (c : SymplecticIndex₂ n) (x : SymplecticIndex₂ n → Fv F v) : LocalSymplecticGroup v n :=
  ⟨SymmetricTransvectionMatrix (Function.update x c.swap 0) (Pi.single c 1), eichler _ _ (by rw [dotProduct_symplecticFormMatrix_single]; simp)⟩
def CoordinateLineMeasure (c : SymplecticIndex₂ n) : Measure (SymplecticIndex₂ n → Fv F v) := (localFieldHaar v).map fun t => Pi.single c t
def Lam (S : Finset (SymplecticIndex₂ n)) : Measure (SymplecticIndex₂ n → Fv F v) :=
  (Measure.pi fun _ : S => localFieldHaar v).map (Function.updateFinset (0 : SymplecticIndex₂ n → Fv F v) S)
instance (c : SymplecticIndex₂ n) : SFinite (CoordinateLineMeasure (v := v) c) := by unfold CoordinateLineMeasure; infer_instance
instance (S : Finset (SymplecticIndex₂ n)) : SFinite (Lam (v := v) S) := by unfold Lam; infer_instance
end LocalCoefficients.SymplecticLocalCoefficients₂
end
end
section
open NumberField Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients₂
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 SymplecticTransfer.GeometricLemmaDoubleCoset WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.FourierJacobiUniqueness LocalHarmonicAnalysis.CasselmanShalikaSymplectic
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
variable {ψ : AddChar (Fv F v) Circle} {n : ℕ} [NeZero n] {a b : SymplecticIndex₂ n} {j j' : Fin n}
theorem lr (j : Fin n) : (.inl j : SymplecticIndex₂ n) ≠ .inr j := by simp
def wj (v : Pl F) (j : Fin n) : LocalSymplecticGroup v n := Sw (lr j) 1
def IndicesAbove (j : Fin n) : Finset (SymplecticIndex₂ n) := Finset.univ.filter fun c => (j : ℕ) < c.elim (↑) (↑)
def MM (j : Fin n) : Measure (LocalSymplecticGroup v n) := (Lam (IndicesAbove j) ∗ CoordinateLineMeasure (.inr j)).map fun x => wj v j * TT (.inr j) x
instance (j : Fin n) : SFinite (MM (v := v) j) := by unfold MM; infer_instance
end LocalCoefficients.SymplecticLocalCoefficients₂
end
end
section
open NumberField Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients₂
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 SymplecticTransfer.GeometricLemmaDoubleCoset WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.FourierJacobiUniqueness LocalHarmonicAnalysis.CasselmanShalikaSymplectic
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
variable {ψ : AddChar (Fv F v) Circle} {n : ℕ} [NeZero n] {j j' : Fin n} {κ : Fin n → Fv F v → ℂ} {θ θ' : Fv F v → ℂ}
def mu (κ : Fin n → Fv F v → ℂ) (d : SymplecticIndex₂ n → Fv F v) : ℂ := ∏ i, κ i (d (.inl i)) * (‖d (.inl i)‖ : ℂ) ^ (n - i)
def dn (θ : Fv F v → ℂ) (x : Fv F v) : ℂ := θ x * (‖x‖ : ℂ)⁻¹
theorem IsQuasiCharacter₃.dn (q : IsQuasiCharacter₃ θ) : IsQuasiCharacter₃ (dn θ) := by
  have := q.tw (-1)
  simp only [Complex.cpow_neg_one] at this
  exact this
end LocalCoefficients.SymplecticLocalCoefficients₂
end
end
section
open NumberField Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients₂
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 SymplecticTransfer.GeometricLemmaDoubleCoset WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.FourierJacobiUniqueness LocalHarmonicAnalysis.CasselmanShalikaSymplectic
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
variable {n : ℕ}
instance nz1 : NeZero (1 + n) := ⟨by omega⟩
instance UnipotentRadical_locallyCompactSpace₂ : LocallyCompactSpace (MaximalParabolicRadical₂ v 1 n) := locallyCompactSpace_closed_subgroup (uSp_closed _)
theorem unipotentMeasure_isHaarMeasure_and_normalized : (dN v 1 n).IsHaarMeasure ∧ dN v 1 n {u | u.1 ∈ Kv (1 + n) v} = 1 :=
  normalizedHaar_spec_of_isCompact_isOpen (B := {g : MaximalParabolicRadical₂ v 1 n | g.1 ∈ Kv _ v}) ((uSp_closed _).isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_integralSp)
    (isOpen_Kv.preimage continuous_subtype_val) ⟨1, one_mem (Kv _ v)⟩
instance dN_haar : (dN v 1 n).IsHaarMeasure := unipotentMeasure_isHaarMeasure_and_normalized.1
end LocalCoefficients.SymplecticLocalCoefficients₂
end
end
section
open NumberField Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients₂
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 SymplecticTransfer.GeometricLemmaDoubleCoset WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.FourierJacobiUniqueness LocalHarmonicAnalysis.CasselmanShalikaSymplectic LocalCoefficients.SymplecticLocalCoefficient
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
variable {ψ : AddChar (Fv F v) Circle} {n : ℕ} [NeZero n] {a : GLv (Fin 1) v} {h h' : LocalSymplecticGroup v n} {l : LocalSymplecticGroup v (1 + n)}
variable {θ : Fv F v → ℂ} {κ : Fin n → Fv F v → ℂ} {Φ : LocalSymplecticGroup v (1 + n) → ℂ} {J : Subgroup (LocalSymplecticGroup v (1 + n))}
def sl (Φ : LocalSymplecticGroup v (1 + n) → ℂ) (g : LocalSymplecticGroup v (1 + n)) (h : LocalSymplecticGroup v n) : ℂ := Φ (iS 1 h * g)
end LocalCoefficients.SymplecticLocalCoefficients₂
end
end
section
open NumberField Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients₂
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 SymplecticTransfer.GeometricLemmaDoubleCoset WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.FourierJacobiUniqueness LocalHarmonicAnalysis.CasselmanShalikaSymplectic LocalCoefficients.SymplecticLocalCoefficient
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
variable {ψ : AddChar (Fv F v) Circle} {n : ℕ} [NeZero n] {a : GLv (Fin 1) v} {h h' : LocalSymplecticGroup v n} {l : LocalSymplecticGroup v (1 + n)}
  {θ χ : Fv F v → ℂ} {κ : Fin n → Fv F v → ℂ} {Φ f : LocalSymplecticGroup v (1 + n) → ℂ} {J : Subgroup (LocalSymplecticGroup v (1 + n))}
  {A 𝒲 : Submodule ℂ (LocalSymplecticGroup v n → ℂ)} {T : (LocalSymplecticGroup v n → ℂ) →ₗ[ℂ] (LocalSymplecticGroup v n → ℂ)} {ρ : Rp (GLv (Fin 1) v)}
variable (ψ κ A T 𝒲) in
structure IsPrincipalSeriesWhittakerMap : Prop where
  q : ∀ i, IsQuasiCharacter₃ (κ i)
  le : A ≤ BorelPrincipalSeries (mu κ)
  ri : IsRightInvariantSpace A
  mp : A.map T = 𝒲
  eq : ∀ g, ∀ f ∈ A, T (rt g f) = rt g (T f)
  wm : IsWhittakerModel₂ ψ 𝒲
section
variable (D : IsPrincipalSeriesWhittakerMap ψ κ A 𝒲 T)
include D
theorem IsPrincipalSeriesWhittakerMap.mem {x} (hx : x ∈ A) : T x ∈ 𝒲 := D.mp ▸ Submodule.mem_map_of_mem hx
variable (S : ∀ g, sl Φ g ∈ A)
include S
end
end LocalCoefficients.SymplecticLocalCoefficients₂
end
end
