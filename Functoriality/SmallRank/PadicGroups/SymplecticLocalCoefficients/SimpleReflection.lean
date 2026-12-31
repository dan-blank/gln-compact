import Functoriality.SmallRank.PadicGroups.SymplecticLocalCoefficients.TateIntegral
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
theorem norm_mem_borelPrincipalSeries (h : f ∈ BorelPrincipalSeries μ) : (fun g => (‖f g‖ : ℂ)) ∈ BorelPrincipalSeries fun d => (‖μ d‖ : ℂ) :=
  ⟨smooth_iff_exists_open_subgroup.2 ⟨stab f, h.1, fun j hj => funext fun g => congrArg (fun z : ℂ => (‖z‖ : ℂ)) (congrFun hj g)⟩,
    fun p hp g => by simp [h.2 p hp]⟩
theorem sgS (h : a ≠ b) (c) : Sg (Sw h (1 : Fv F v)) c (τ h c) := fun j e =>
  norm_eq_zero.1 (((monomial_rootReflectionElement h).1 c j).trans (if_neg e))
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
abbrev wl (v : Pl F) (n : ℕ) : LocalSymplecticGroup v n := wSp n (Fv F v)
omit [NeZero n] in
theorem longWeylElement_apply (i j) : (wl v n).val i j = if j = i.swap then sg _ i else 0 := by
  rcases i with i | i <;> rcases j with j | j <;> simp [wl, wSp, sg, one_apply, eq_comm]
  split_ifs <;> simp
def eN (ψ : AddChar (Fv F v) Circle) {k} (g : Sp k (Fv F v)) : ℂ := ψ (genericCharacterArg 2⁻¹ g)
theorem unipotentCharacter_ne_zero₂ {k} (x : Sp k (Fv F v)) : eN ψ x ≠ 0 := Circle.coe_ne_zero _
theorem bigN (k) : GeometricLemmaDoubleCoset.Big (BorelUnipotentSp k v) := by
  have ex := SymplecticTransfer.G2.exh (φ := MonoidHom.id (Sp k (Fv F v))) IsClosedEmbedding.id (lB k)
  rw [show (localUnipotentRadicalSp v (lB k)).comap (MonoidHom.id _) = BorelUnipotentSp k v by rw [BorelUnipotentSp, ← weight_borelCocharacter]; rfl] at ex
  exact big_of (unipotentRadicalSp_closed _) ex
variable (ψ) in
def IsBigCellTestVector (μ : (SymplecticIndex₂ n → Fv F v) → ℂ) (J : Subgroup (LocalSymplecticGroup v n)) (f : LocalSymplecticGroup v n → ℂ) : Prop := f ∈ BorelPrincipalSeries μ ∧
  (∀ j ∈ J, ∀ g, eN ψ j * f (g * j) = f g) ∧ ∀ g, f g ≠ 0 → ∃ p ∈ BB v n, ∃ j ∈ J, g = p * wl v n * j
def Aν (ν : Measure (LocalSymplecticGroup v n)) (f : LocalSymplecticGroup v n → ℂ) (g : LocalSymplecticGroup v n) : ℂ := ∫ x, f (x * g) ∂ν
def IntegralOperatorIntertwines (ν : Measure (LocalSymplecticGroup v n)) (μ μ' : (SymplecticIndex₂ n → Fv F v) → ℂ) : Prop :=
  ∀ f ∈ BorelPrincipalSeries μ, (∀ g, Integrable (fun x => f (x * g)) ν) ∧ Aν ν f ∈ BorelPrincipalSeries μ'
abbrev nm (μ : (SymplecticIndex₂ n → Fv F v) → ℂ) (d : SymplecticIndex₂ n → Fv F v) : ℂ := ‖μ d‖
variable (ψ) in
structure SimpleReflectionIntegralStep (ν : Measure (LocalSymplecticGroup v n)) (μ μ' : (SymplecticIndex₂ n → Fv F v) → ℂ) (γ : ℂ) : Prop where
  op : IntegralOperatorIntertwines ν μ μ'
  opn : IntegralOperatorIntertwines ν (nm μ) (nm μ')
  testElement : EventuallyCompactOpen (BorelUnipotentSp n v) fun J => ∀ f, IsBigCellTestVector ψ μ J f → IsBigCellTestVector ψ μ' J (Aν ν f) ∧ Aν ν f (wl v n) = γ * f (wl v n)
theorem continuous_of_mem_borelPrincipalSeries (h : f ∈ BorelPrincipalSeries μ) : Continuous f := h.1.isLocallyConstant.continuous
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
theorem IntegralOperatorIntertwines.comp [SFinite ν] [SFinite ν'] (A : IntegralOperatorIntertwines ν μ μ') (A' : IntegralOperatorIntertwines ν (nm μ) (nm μ')) (B' : IntegralOperatorIntertwines ν' (nm μ') (nm μ''))
    (h : f ∈ BorelPrincipalSeries μ) : (∀ g, Integrable (fun x => f (x * g)) (ν ∗ₘ ν')) ∧ Aν (ν ∗ₘ ν') f = Aν ν' (Aν ν f) := by
  have c : ∀ g, Continuous fun x => f (x * g) := fun g => (continuous_of_mem_borelPrincipalSeries h).comp (continuous_mul_const g)
  have I : ∀ g, Integrable (fun p : LocalSymplecticGroup v n × LocalSymplecticGroup v n => f (p.1 * p.2 * g)) (ν.prod ν') := fun g => by
    refine (integrable_prod_iff' ((c g).comp continuous_mul).aestronglyMeasurable).2 ⟨.of_forall fun y => ?_, ?_⟩
    · simpa only [mul_assoc, Function.comp] using (A f h).1 (y * g)
    · have := ((B' _ (A' _ (norm_mem_borelPrincipalSeries h)).2).1 g).re
      simpa only [Aν, integral_complex_ofReal, RCLike.re_to_complex, Complex.ofReal_re, ← mul_assoc, Function.comp] using this
  refine ⟨fun g => (integrable_map_measure (c g).aestronglyMeasurable measurable_mul.aemeasurable).2 (I g), funext fun g => ?_⟩
  rw [Aν, mconv, integral_map measurable_mul.aemeasurable (c g).aestronglyMeasurable, integral_prod_symm _ (I g)]
  simp only [Aν, mul_assoc]
theorem normCharacter_idempotent : nm (nm μ) = nm μ := funext fun d => by simp [nm]
theorem SimpleReflectionIntegralStep.comp [SFinite ν] [SFinite ν'] (A : SimpleReflectionIntegralStep ψ ν μ μ' γ) (B : SimpleReflectionIntegralStep ψ ν' μ' μ'' γ') : SimpleReflectionIntegralStep ψ (ν ∗ₘ ν') μ μ'' (γ * γ') := by
  refine ⟨fun f h => ?_, fun f h => ?_, (A.testElement.and (bigN n) B.testElement).mono fun J _ k f h => ?_⟩
  · have := A.op.comp A.opn B.opn h
    exact ⟨this.1, this.2 ▸ (B.op _ (A.op f h).2).2⟩
  · have := A.opn.comp (μ'' := nm μ'') (by simpa only [normCharacter_idempotent] using A.opn) (by simpa only [normCharacter_idempotent] using B.opn) h
    exact ⟨this.1, this.2 ▸ (B.opn _ (A.opn f h).2).2⟩
  · rw [(A.op.comp A.opn B.opn h.1).2]
    exact ⟨(k.2 _ (k.1 f h).1).1, by rw [(k.2 _ (k.1 f h).1).2, (k.1 f h).2]; ring⟩
theorem IsBigCellTestVector.smul {J} (h : IsBigCellTestVector ψ μ J f) (c : ℂ) : IsBigCellTestVector ψ μ J (c • f) :=
  ⟨(BorelPrincipalSeries μ).smul_mem c h.1, fun j hj g => by rw [Pi.smul_apply, Pi.smul_apply, ← h.2.1 j hj g]; simp [mul_left_comm],
    fun g hg => h.2.2 g (right_ne_zero_of_mul hg)⟩
theorem SimpleReflectionIntegralStep.smul (A : SimpleReflectionIntegralStep ψ ν μ μ' γ) (c : ℝ≥0) : SimpleReflectionIntegralStep ψ (c • ν) μ μ' (c * γ) := by
  have e : ∀ f, Aν (c • ν) f = (c : ℂ) • Aν ν f := fun f => funext fun g => by simp [Aν, integral_smul_nnreal_measure, NNReal.smul_def]
  have O : ∀ μ μ', IntegralOperatorIntertwines ν μ μ' → IntegralOperatorIntertwines (c • ν) μ μ' := fun μ μ' O f h =>
    ⟨fun g => ((O f h).1 g).smul_measure_nnreal, e f ▸ (BorelPrincipalSeries μ').smul_mem _ (O f h).2⟩
  exact ⟨O _ _ A.op, O _ _ A.opn, A.testElement.mono fun J _ k f h => by
    rw [e]; exact ⟨(k f h).1.smul _, by simp [(k f h).2, mul_assoc]⟩⟩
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
def j0 (n : ℕ) : Fin (1 + n) := ⟨0, by omega⟩
abbrev il (n : ℕ) : SymplecticIndex₂ (1 + n) := .inl (j0 n)
abbrev ir (n : ℕ) : SymplecticIndex₂ (1 + n) := .inr (j0 n)
theorem wq (c : SymplecticIndex₂ (1 + n)) : wtL (maximalParabolicCocharacter 1 n) c = if c = il n then 1 else if c = ir n then -1 else 0 := by
  rcases c with c | c <;> simp only [wtL, maximalParabolicCocharacter, j0, Fin.ext_iff, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] <;>
    split_ifs <;> simp_all [j0]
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
abbrev w1 (v : Pl F) (n : ℕ) : LocalSymplecticGroup v (1 + n) := wj v (j0 n)
theorem iS_mul (h h' : LocalSymplecticGroup v n) : iS 1 (h * h') = iS 1 h * iS 1 h' := lev_uniq lev_iS (by simpa using lev_mul lev_iS lev_iS)
theorem index_eq_left_or_right_or_embed (c : SymplecticIndex₂ (1 + n)) : c = il n ∨ c = ir n ∨ ∃ x, c = eS 1 n x := by
  by_cases a : c = il n
  · exact .inl a
  by_cases b : c = ir n
  · exact .inr (.inl b)
  · exact .inr (.inr (let ⟨x, e⟩ := (lev_lamQ_zero_eS.2 c).1 (by simp [SymplecticLocalCoefficients₂.wq, a, b]); ⟨x, e.symm⟩))
theorem weight_embedIndex_eq_zero (x : SymplecticIndex₂ n) : wtL (maximalParabolicCocharacter 1 n) (eS 1 n x) = 0 := (lev_lamQ_zero_eS.2 _).2 ⟨x, rfl⟩
theorem e_ne (x : SymplecticIndex₂ n) : eS 1 n x ≠ il n ∧ eS 1 n x ≠ ir n := by
  have := weight_embedIndex_eq_zero x
  rw [SymplecticLocalCoefficients₂.wq] at this
  constructor <;> intro e <;> simp [e] at this
theorem w_τ (c : SymplecticIndex₂ (1 + n)) : τ (lr (j0 n)) c = if c = il n then ir n else if c = ir n then il n else c := by
  simp only [τ_apply, τf]; split_ifs <;> simp_all
theorem w_e (x : SymplecticIndex₂ n) : τ (lr (j0 n)) (eS 1 n x) = eS 1 n x ∧ (w1 v n).val (eS 1 n x) (eS 1 n x) = 1 := by
  refine ⟨by simp [w_τ, e_ne], ?_⟩
  rw [w1, wj, rep_S _ one_ne_zero, Φ_val (lr _)]; simp [e_ne]
theorem weight_reflection_eq_neg (c) : wtL (maximalParabolicCocharacter 1 n) (τ (lr (j0 n)) c) = -wtL (maximalParabolicCocharacter 1 n) c := by
  rcases index_eq_left_or_right_or_embed c with rfl | rfl | ⟨x, rfl⟩
  · simp [w_τ, SymplecticLocalCoefficients₂.wq]
  · simp [w_τ, SymplecticLocalCoefficients₂.wq]
  · simp [w_τ, e_ne, weight_embedIndex_eq_zero]
theorem weylElement_signedPermutation (c) : Sg (w1 v n) c (τ (lr (j0 n)) c) := sgS _ c
theorem lev_w (k : Lev a h l) : Lev a⁻¹ h (w1 v n * l * (w1 v n)⁻¹) := by
  refine ⟨mem_leviSp.2 fun x y e => (mon_ne weylElement_signedPermutation _ _ _).2 (mem_leviSp.1 k.1 _ _ (by rw [weight_reflection_eq_neg, weight_reflection_eq_neg]; omega)), fun i j => ?_,
    fun x y => ?_⟩
  · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    show (_ * _ * _ : LocalSymplecticGroup v (1 + n)).val (il n) (il n) = _
    rw [monomial_conj_val weylElement_signedPermutation, mul_right_comm, mul_inv_cancel₀ (weylElement_signedPermutation _).ne, one_mul, τ_a]; exact lev_m k 0 0
  · show (_ * _ * _ : LocalSymplecticGroup v (1 + n)).val (eS 1 n x) (eS 1 n y) = _
    rw [monomial_conj_val weylElement_signedPermutation, (w_e (v := v) x).1, (w_e (v := v) y).1, (w_e x).2, (w_e y).2, inv_one, one_mul, mul_one]; exact k.2.2 x y
theorem w_iS (h : LocalSymplecticGroup v n) : w1 v n * iS 1 h = iS 1 h * w1 v n :=
  mul_inv_eq_iff_eq_mul.1 (lev_uniq (lev_w lev_iS) (by simpa using lev_iS))
theorem longWeylElement_succ_eq_mul : wl v (1 + n) = w1 v n * iS 1 (wl v n) := Subtype.ext (Matrix.ext fun x y => by
  have o : ∀ c, c = il n ∨ c = ir n → ∀ d, (iS 1 (wl v n)).val c d = (1 : Matrix _ _ (Fv F v)) c d ∧
      (iS 1 (wl v n)).val d c = (1 : Matrix _ _ (Fv F v)) d c := fun c hc d => by
    have : c ∉ Set.range (AutomorphicRepresentationsGL.Sp.ee (Fin.natAddOrderEmb 1 : Fin n ↪o Fin (1 + n))) := by
      rintro ⟨x, rfl⟩; exact hc.elim (e_ne x).1 (e_ne x).2
    exact ⟨LocalHarmonicAnalysis.RodierWhittakerHeredity.jSp_o _ _ (.inl this), LocalHarmonicAnalysis.RodierWhittakerHeredity.jSp_o _ _ (.inr this)⟩
  rw [(weylElement_signedPermutation x).row, longWeylElement_apply]
  rcases index_eq_left_or_right_or_embed x with rfl | rfl | ⟨x, rfl⟩
  · rw [τ_a, (o _ (.inr rfl) y).1, w1, wj, rep_S _ one_ne_zero, Φ_val (lr _)]; simp [sg, one_apply, eq_comm]; rfl
  · rw [τ_b, (o _ (.inl rfl) y).1, w1, wj, rep_S _ one_ne_zero, Φ_val (lr _)]; simp [sg, one_apply, eq_comm]; rfl
  rw [(w_e (v := v) x).1, (w_e x).2, one_mul]
  rcases index_eq_left_or_right_or_embed y with rfl | rfl | ⟨y, rfl⟩
  · rw [(o _ (.inl rfl) _).2, one_apply_ne (e_ne x).1, if_neg fun e => (e_ne x).2 (swap_eq.1 e.symm)]
  · rw [(o _ (.inr rfl) _).2, one_apply_ne (e_ne x).2, if_neg fun e => (e_ne x).1 (swap_eq.1 e.symm)]
  · rw [show (iS 1 (wl v n)).val (eS 1 n x) (eS 1 n y) = _ from lev_iS.2.2 x y, longWeylElement_apply]
    rcases x with x | x <;> rcases y with y | y <;> simp [eS, sg])
theorem exists_eq_embedding_of_mem_unipotent_levi {u} (hu : u ∈ BorelUnipotentSp (1 + n) v) (hm : u ∈ MaximalParabolicLevi v 1 n) : ∃ h ∈ BorelUnipotentSp n v, u = iS 1 h ∧ eN ψ u = eN ψ h := by
  let q : InducedWhittakerFunctional.SymplecticParabolicBlock v 1 n := ⟨u, leviSp_le _ hm⟩
  have L : Lev (InducedWhittakerFunctional.pr q).1 (InducedWhittakerFunctional.pr q).2 u := (InducedWhittakerFunctional.lev_iff (l := q)).2 ⟨hm, rfl⟩
  have t := InducedWhittakerFunctional.pr_unipotent_of_mem_NS (l := q) hu
  refine ⟨_, t.2, lev_uniq (eq_one_of_unitriangular_fin_one t.1 ▸ L) lev_iS, ?_⟩
  rw [eN, InducedWhittakerFunctional.arg_lev (l := q) hm, eq_one_of_unitriangular_fin_one t.1]; simp [supA, eN]
def cn (θ : Fv F v → ℂ) (κ : Fin n → Fv F v → ℂ) : Fin (1 + n) → Fv F v → ℂ := Fin.addCases (fun _ => θ) κ
variable {θ : Fv F v → ℂ} {κ : Fin n → Fv F v → ℂ} {Φ : LocalSymplecticGroup v (1 + n) → ℂ} {J : Subgroup (LocalSymplecticGroup v (1 + n))}
def sl (Φ : LocalSymplecticGroup v (1 + n) → ℂ) (g : LocalSymplecticGroup v (1 + n)) (h : LocalSymplecticGroup v n) : ℂ := Φ (iS 1 h * g)
def iH (v : Pl F) (n : ℕ) [NeZero n] : LocalSymplecticGroup v n →* LocalSymplecticGroup v (1 + n) := MonoidHom.mk' (iS 1) iS_mul
theorem IsBigCellTestVector.dec (hJ : J ≤ BorelUnipotentSp (1 + n) v) {μ} (T : IsBigCellTestVector ψ μ J Φ) {x} (hx : Φ x ≠ 0) : ∃ b ∈ BB v (1 + n), ∃ j ∈ J, ∃ h ∈ BorelUnipotentSp n v,
    pj (maximalParabolicCocharacter 1 n) j = iS 1 h ∧ x = b * iS 1 (wl v n * h) * w1 v n * ((pj (maximalParabolicCocharacter 1 n) j)⁻¹ * j) := by
  obtain ⟨b, hb, j, hj, rfl⟩ := T.2.2 x hx
  obtain ⟨h, a, e, -⟩ := exists_eq_embedding_of_mem_unipotent_levi (ψ := ψ) (InducedWhittakerFunctional.pj_lamQ_mem_NS (hJ hj)) (leviProjection_mem_leviSp (InducedWhittakerFunctional.V_le (hJ hj)))
  refine ⟨b, hb, j, hj, h, a, e, ?_⟩
  rw [longWeylElement_succ_eq_mul, mul_assoc b (iS 1 _), ← w_iS, e, iS_mul]; group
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
variable {ψ : AddChar (Fv F v) Circle} {n : ℕ} [NeZero n] {a0 : GLv (Fin 1) v} {h0 hu φ1 : LocalSymplecticGroup v n} {z : LocalSymplecticGroup v (1 + n)}
  {θ χ : Fv F v → ℂ} {κ : Fin n → Fv F v → ℂ} {Φ f : LocalSymplecticGroup v (1 + n) → ℂ} {J : Subgroup (LocalSymplecticGroup v (1 + n))}
  {A 𝒲 : Submodule ℂ (LocalSymplecticGroup v n → ℂ)} {T : (LocalSymplecticGroup v n → ℂ) →ₗ[ℂ] (LocalSymplecticGroup v n → ℂ)} {ρ : Rp (GLv (Fin 1) v)} {φ : LocalSymplecticGroup v n → ℂ}
attribute [local irreducible] AutomorphicRepresentationsGL.Sp.w0
theorem IsBigCellTestVector.ne {μ} {J : Subgroup (LocalSymplecticGroup v n)} (h : IsBigCellTestVector ψ μ J φ) (h0 : φ ≠ 0) : φ (wl v n) ≠ 0 := fun e => h0 (funext fun g => by_contra fun c => by
  obtain ⟨p, hp, j, hj, rfl⟩ := h.2.2 g c
  have := h.2.1 j hj (p * wl v n)
  rw [h.1.2 p hp, e, mul_zero] at this
  exact mul_ne_zero (unipotentCharacter_ne_zero₂ j) c this)
variable (a0 h0 hu z) in
def LongWeylDecomposition : Prop := AutomorphicRepresentationsGL.Sp.Lev a0 h0 z ∧ h0 ∈ BB v n ∧ hu ∈ BorelUnipotentSp n v ∧ (∀ h, iS 1 h * z = z * iS 1 h) ∧ (w0 v 1 n)⁻¹ = iS 1 hu * z * w1 v n ∧
    ∀ (a : GLv (Fin 1) v) (h : LocalSymplecticGroup v n) l, AutomorphicRepresentationsGL.Sp.Lev a h l → AutomorphicRepresentationsGL.Sp.Lev a⁻¹ (hu⁻¹ * h * hu) (w0 v 1 n * l * (w0 v 1 n)⁻¹)
def tw (χ : Fv F v → ℂ) (s : ℂ) (x : Fv F v) : ℂ := χ x * (‖x‖ : ℂ) ^ s
end LocalCoefficients.SymplecticLocalCoefficients₂
end
end
