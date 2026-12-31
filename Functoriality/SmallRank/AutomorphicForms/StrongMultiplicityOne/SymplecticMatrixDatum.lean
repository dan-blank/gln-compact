import Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.ArchimedeanGroup
import Functoriality.SmallRank.RealGroups.SmoothVectors.Hypotheses
import Functoriality.SmallRank.PadicGroups.GelfandKazhdan.BesselSupport
import Functoriality.SmallRank.AutomorphicForms.FlathSymplectic.WhittakerFunctional
section
open Set Filter Topology MeasureTheory Matrix
open scoped Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.StrongMultiplicityOne₂.X
open SymplecticTransfer IntertwinerWhittakerLemmas RealWhittakerUniqueness AdelicSymplecticBasics
open SymplecticTransfer.G1 (sg symplectic_inv_apply)
open GelfandKazhdan (ρ ρ_l ρ_r ρ_swap ρ_lt borelWeight_swap)
variable {W : Type} [Fintype W] {n : ℕ}
def th (x : Mat n ℝ) : Mat n ℝ := of fun a b => sg ℝ a * sg ℝ b * x b.swap a.swap
theorem th_eq (x : Mat n ℝ) : th x = -J (Fin n) ℝ * xᵀ * J (Fin n) ℝ := Matrix.ext fun a b => by
  rcases a with a | a <;> rcases b with b | b <;> simp [th, Matrix.J, Matrix.mul_apply, sg, Matrix.one_apply]
theorem mem_Sp_of_th_mul_eq_one {x : Mat n ℝ} (h : th x * x = 1) : x ∈ Sp n ℝ := SymplecticGroup.mem_iff'.2 (by
  have := congrArg (J (Fin n) ℝ * ·) h
  simpa only [th_eq, ← Matrix.mul_assoc, Matrix.mul_neg, J_squared, neg_neg, Matrix.one_mul, Matrix.mul_one] using this)
theorem lie {x : Mat n ℝ} : x * J (Fin n) ℝ + J (Fin n) ℝ * xᵀ = 0 ↔ th x = -x := by
  rw [th_eq, Matrix.neg_mul, Matrix.neg_mul, _root_.neg_inj]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [eq_neg_of_add_eq_zero_right h, Matrix.neg_mul, Matrix.mul_assoc, J_squared]; simp
  · conv_lhs => rw [← h, Matrix.mul_assoc, J_squared]
    rw [h]; simp
def ee : Fin n ⊕ Fin n → ℝ := Sum.elim (fun i => (-1) ^ (i : ℕ)) fun i => (-1) ^ (i : ℕ)
def cc (x : Mat n ℝ) : Mat n ℝ := diagonal (fun a => ee a * sg ℝ a) * x * diagonal fun a => ee a * sg ℝ a
def thL : Mat n ℝ →ₗ[ℝ] Mat n ℝ where
  toFun := th
  map_add' x y := by simp [th_eq, Matrix.mul_add, Matrix.add_mul, add_comm]
  map_smul' c x := by simp [th_eq]
def symplecticMatrixComponent (w : W) : IntertwinerWhittakerLemmas.SymplecticProductMatrixAlgebra W n →ₐ[ℝ] Matrix (Fin (n + n)) (Fin (n + n)) ℂ :=
  ((reindexAlgEquiv ℝ ℂ (ρ n)).toAlgHom.comp (Algebra.ofId ℝ ℂ).mapMatrix).comp (Pi.evalAlgHom ℝ _ w)
theorem rho_ap (w : W) (a : IntertwinerWhittakerLemmas.SymplecticProductMatrixAlgebra W n) (i j) : symplecticMatrixComponent w a i j = (a w ((ρ n).symm i) ((ρ n).symm j) : ℂ) := rfl
theorem rho_inj {w : W} {a b : IntertwinerWhittakerLemmas.SymplecticProductMatrixAlgebra W n} (h : symplecticMatrixComponent w a = symplecticMatrixComponent w b) : a w = b w := Matrix.ext fun i j => by
  simpa [rho_ap] using congrFun (congrFun h (ρ n i)) (ρ n j)
theorem sw (i : Fin (n + n)) : ((ρ n).symm i).swap = (ρ n).symm i.rev := (ρ n).injective (by simp [ρ_swap])
def Th (x : Matrix (Fin (n + n)) (Fin (n + n)) ℂ) : Matrix (Fin (n + n)) (Fin (n + n)) ℂ :=
  of fun i j => (sg ℝ ((ρ n).symm i) * sg ℝ ((ρ n).symm j) : ℝ) * x j.rev i.rev
theorem rho_th (w : W) (a : IntertwinerWhittakerLemmas.SymplecticProductMatrixAlgebra W n) : symplecticMatrixComponent w (fun w => th (a w)) = Th (symplecticMatrixComponent w a) := Matrix.ext fun i j => by
  simp [rho_ap, th, Th, sw]
theorem uni_mul {N : ℕ} {x y : Matrix (Fin N) (Fin N) ℂ} (h : Uni x) (h' : Uni y) : Uni (x * y) :=
  UniT.mul (u := GeneralLinearGroup.mkOfDetNeZero x (det_uni h)) (u' := GeneralLinearGroup.mkOfDetNeZero y (det_uni h')) h h'
theorem lift {u : W → Matrix (Fin (n + n)) (Fin (n + n)) ℂ} (re : ∀ w, u w = (u w).map conj) (h : ∀ w, Th (u w) * u w = 1) :
    ∃ a, ∀ w, symplecticMatrixComponent w ((spL W n).r a) = u w := by
  let a : IntertwinerWhittakerLemmas.SymplecticProductMatrixAlgebra W n := fun w => of fun i j => (u w (ρ n i) (ρ n j)).re
  have e : ∀ w, symplecticMatrixComponent w a = u w := fun w => Matrix.ext fun i j => by
    simpa [rho_ap, a] using Complex.conj_eq_iff_re.1 (congrFun (congrFun (re w) i) j).symm
  exact ⟨fun w => ⟨a w, mem_Sp_of_th_mul_eq_one (rho_inj (a := (fun w => th (a w)) * a) (b := 1) (by
    rw [map_mul, rho_th, e, h, map_one]))⟩, e⟩
end LocalHarmonicAnalysis.StrongMultiplicityOne₂.X
end
end
section
open Set Filter Topology MeasureTheory Matrix
open scoped Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.StrongMultiplicityOne₂.X
open SymplecticTransfer IntertwinerWhittakerLemmas RealWhittakerUniqueness AdelicSymplecticBasics
open SymplecticTransfer.G1 (sg symplectic_inv_apply)
open GelfandKazhdan (ρ ρ_l ρ_r ρ_swap ρ_lt borelWeight_swap)
variable {W : Type} [Fintype W] {n : ℕ}
def Y0 (n : ℕ) : Mat n ℝ := fromBlocks (of fun i j => if (i : ℕ) = j + 1 then 1 else 0) 0
  (of fun i j => if (j : ℕ) + 1 = n ∧ (i : ℕ) + 1 = n then 1 else 0) (of fun i j => if (j : ℕ) = i + 1 then -1 else 0)
variable {α : W → ℝ} {hα : ∀ w, α w ≠ 0} {u : LocalHarmonicAnalysis.SymplecticRealProduct W n}
end LocalHarmonicAnalysis.StrongMultiplicityOne₂.X
end
end
section
open Set Filter Topology MeasureTheory NormedSpace
open scoped Pointwise InnerProductSpace Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
noncomputable section
namespace LocalHarmonicAnalysis.StrongMultiplicityOne₂.X
open SymplecticTransfer NumberField AdelicSymplecticBasics EisensteinContinuation.N GlobalFlathSymplectic
open IntertwinerWhittakerLemmas hiding hasProportionalFunctionals_whittakerFunctional exists_whittakerFunctional_semilocal_proportional exists_whittakerFunctional_archimedean_proportional
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
variable {n : ℕ} {m : SymplecticMeasureData F S0 n} [m.μ.IsHaarMeasure] [m.μ.IsMulRightInvariant] {σ σ' : Submodule ℂ (GA F S0 n → ℂ)}
variable (S0 n) in
def eS : (Fin 0 → Multiplicative ℝ) × GA F S0 n ≃ₜ* ArchimedeanSymplecticGroup F n × (GS F S0 n × FiniteAdelicSymplecticGroup F S0 n) where
  toFun z := (z.2.1.1, z.2.1.2, z.2.2)
  invFun z := (1, (z.1, z.2.1), z.2.2)
  left_inv z := Prod.ext (Subsingleton.elim _ _) rfl
  right_inv z := rfl
  map_mul' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
variable (S0 n) in
def pS : ArchimedeanSymplecticGroup F n × (GS F S0 n × FiniteAdelicSymplecticGroup F S0 n) →* GA F S0 n where
  toFun z := ((z.1, z.2.1), z.2.2)
  map_one' := rfl
  map_mul' _ _ := rfl
theorem exS (hn : 1 ≤ n) (ψ : GlobalAddCharacter F S0) : ∃ W, WhittakerFunctionalData₂ m.fd (eS S0 n) (pS S0 n) W (· ∈ adelicUnipotentRadicalSp S0 (wtB n)) (fun u => (ψ.N u)⁻¹) ∧
    ∀ g φ, W ((πB m.fd).ρ g (ambientHilbertEmbedding m.fd φ)) = Wφ ψ m φ.1 g := by
  let w : C2S (ΓG S0 n) m.μ m.D ∅ →ₗ[ℂ] ℂ :=
    { toFun := fun φ => Wφ ψ m φ.1 1
      map_add' := fun a b => WhittakerL2Bounds.W_add ψ m a.2.1 b.2.1 1
      map_smul' := fun c a => WhittakerL2Bounds.W_smul ψ m c 1 }
  obtain ⟨l, hl⟩ := (ambientHilbertEmbedding m.fd).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (EisensteinContinuation.N.hilbertEmbedding_injective _ m.fd))
  have e : ∀ φ, (w ∘ₗ l) (ambientHilbertEmbedding m.fd φ) = Wφ ψ m φ.1 1 := fun φ => congrArg w (LinearMap.congr_fun hl φ)
  have e' : ∀ g φ, (w ∘ₗ l) ((πB m.fd).ρ g (ambientHilbertEmbedding m.fd φ)) = Wφ ψ m φ.1 g := fun g φ =>
    (congrArg _ (π0_j _ m.fd g φ)).trans ((e _).trans (by simp only [Wφ, mul_one]; rfl))
  refine ⟨w ∘ₗ l, ⟨fun _ => ΓG_inter, fun _ => rfl, LGrp.prod lgS lgf, ?_, fun u hu φ => by
    rw [e', e, ← WhittakerL2Bounds.W_left ψ m (WhittakerFunctionals.inMeas_of m (inVol hn m)) φ.2.2.1 hu, mul_one]⟩, e'⟩
  obtain ⟨K, hK, hE⟩ := m.q.2.2.2
  refine ⟨_, hK.image continuous_subtype_val, fun φ C h => ?_⟩
  rw [e]
  exact WhittakerL2Bounds.W_le ψ m fun u hu => by rw [mul_one]; exact h _ ⟨u, hE hu, rfl⟩
variable {E : URep (ArchimedeanSymplecticGroup F n)}
theorem lam (hn : 1 ≤ n) (ψ : GlobalAddCharacter F S0) (hσ : IsCusp m σ) (ι : JSp E (ur (piS hσ)) archimedeanInclusionSp nonarchimedeanInclusionSp) :
    ∃ Λ, IsWhittakerFunctionalForm (fun u => ∀ w, u w ∈ unipotentRadicalSp (wtB n) ℝ) (symplecticGenericCharacter (-ψ.α)) E Λ ∧ ∀ x, E.IsKFiniteVector (ArchimedeanCompactSetSp F n) x → ∀ a : ArchimedeanSymplecticGroup F n → ℂ, Cc a →
      ∫ g, a g • E.ρ g x ∂(Measure.pi fun _ => Measure.haar) = x → ∀ g,
      Λ (fun y => a (g⁻¹ * y)) x = W0 hσ ψ ((ur (piS hσ)).ρ (archimedeanInclusionSp g) (ι.1 x)) := by
  let ν : Measure (ArchimedeanSymplecticGroup F n) := Measure.pi fun _ => Measure.haar
  obtain ⟨W, S, hW⟩ := exS (m := m) hn ψ
  obtain ⟨T, t1, t2⟩ := exists_intertwiner_automorphicHilbertSpace hσ
  have q : ∀ g x, (T.comp ι.1) (E.ρ g x) = (πB m.fd).ρ (pS S0 n (g, 1)) ((T.comp ι.1) x) := fun g x =>
    (congrArg T (ι.2.1 g x)).trans (t2 _ _)
  refine ⟨_, S.wf ν (T.comp ι.1) q (ι.2.2.mono fun k h x => (t2 _ _).symm.trans (congrArg T (h x)))
    fun u hu => ⟨mem_adelicRadicalSp_iff_unipotentRadicalSp.2 ⟨hu, fun _ => one_mem _, one_mem _⟩, unipotentCharacter_archimedean_inv ψ u⟩, fun x hx a ha e g => ?_⟩
  obtain ⟨φ, r⟩ := kf_rep hn hσ ι hx
  obtain ⟨h, r'⟩ := t1 φ
  have : opG ν (pS S0 n) (πB m.fd) a ((T.comp ι.1) x) = (T.comp ι.1) x := by
    refine Eq.trans ?_ (((T.comp ι.1).integral_comp_comm (μ := ν) (φ := fun g => a g • E.ρ g x)
      ((ha.1.smul (E.cont x)).integrable_of_hasCompactSupport ha.2.smul_right)).trans (congrArg _ e))
    exact integral_congr_ae (.of_forall fun g => ((map_smul _ _ _).trans (congrArg _ (q g x))).symm)
  refine (congrArg W ((op_l ν (πB m.fd) a g _ (S.int ν _ ha _)).trans (congrArg _ this))).trans ?_
  rw [show W0 hσ ψ ((ur (piS hσ)).ρ (archimedeanInclusionSp g) (ι.1 x)) = _ from r ▸ whittakerFunctional_translate_cuspEmbedding hσ ψ φ (archimedeanInclusionSp g)]
  exact (congrArg (fun v => W ((πB m.fd).ρ _ v)) ((congrArg T r.symm).trans r')).trans (hW _ _)
end LocalHarmonicAnalysis.StrongMultiplicityOne₂.X
end
end
section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator ComplexConjugate InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.StrongMultiplicityOne₂
open SymplecticTransfer IntertwinerWhittakerLemmas AdelicSymplecticBasics
def MatrixDatumUniqueness : Prop := ∀ (G A : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NormedRing A] [NormedAlgebra ℝ A]
  [FiniteDimensional ℝ A] (L : LG G A) (W : Type) [Fintype W] (n : ℕ) (M : RealWhittakerUniqueness.QuasiSplitMatrixData L W n) (μ : Measure G)
  [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (E : URep G) (P P' : (G → ℂ) →ₗ[ℂ] E.E), RealWhittakerUniqueness.IsBoundedIntertwiner P → RealWhittakerUniqueness.IsBoundedIntertwiner P' →
  (∀ a, RealWhittakerUniqueness.IsContinuousCompactSupport₂ a → ∀ u, M.InUnipotentRadical u → P (fun g => a (u * g)) = M.χ u • P a) →
  (∀ a, RealWhittakerUniqueness.IsContinuousCompactSupport₂ a → ∀ u, M.InUnipotentRadical u → P' (fun g => a (u * g)) = M.χ u • P' a) → (∃ a ∈ RealWhittakerUniqueness.SmoothTestFunctions L, P a ≠ 0) →
  ∃ c : ℂ, ∀ a ∈ RealWhittakerUniqueness.SmoothTestFunctions L, P' a = c • P a
theorem bridge (U : MatrixDatumUniqueness) {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NormedRing A] [NormedAlgebra ℝ A]
    [FiniteDimensional ℝ A] {L : LG G A} {W : Type} [Fintype W] {n : ℕ} (M : RealWhittakerUniqueness.QuasiSplitMatrixData L W n) (μ : Measure G)
    [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {N : G → Prop} {χ : G → ℂ}
    (h : ∀ u, M.InUnipotentRadical u → N u⁻¹ ∧ conj (χ u⁻¹) = M.χ u) (E : URep G) (Λ Λ') (w : IsWhittakerFunctionalForm N χ E Λ) (w' : IsWhittakerFunctionalForm N χ E Λ')
    (a0 x0) (t0 : L.Test a0) (n0 : Λ (fun g => a0 (L.r g)) x0 ≠ 0) :
    ∃ c : ℂ, ∀ a, L.Test a → ∀ x, Λ' (fun g => a (L.r g)) x = c * Λ (fun g => a (L.r g)) x := by
  obtain ⟨P, p1, p2, p3⟩ := riesz w
  obtain ⟨P', p1', p2', p3'⟩ := riesz w'
  have t : ∀ a, L.Test a → (fun g => conj (a (L.r g))) ∈ RealWhittakerUniqueness.SmoothTestFunctions L := fun a t =>
    RealWhittakerUniqueness.comp_mem_smoothTestFunctions (a := fun M => conj (a M)) ⟨Complex.conjCLE.contDiff.comp t.1, (Cc.cj ⟨t.cont, t.2⟩).2⟩
  obtain ⟨c, hc⟩ := U G A L W n M μ E P P' p1 p1' (fun a ha u hu => (h u hu).2 ▸ p3 a ha u (h u hu).1)
    (fun a ha u hu => (h u hu).2 ▸ p3' a ha u (h u hu).1) ⟨_, t a0 t0, fun z => n0 (by
      simpa [z] using (p2 _ (RealWhittakerUniqueness.isContinuousCompactSupport_of_smoothTest (t a0 t0)) x0).symm)⟩
  refine ⟨conj c, fun a ta x => ?_⟩
  have := p2' _ (RealWhittakerUniqueness.isContinuousCompactSupport_of_smoothTest (t a ta)) x
  rw [hc _ (t a ta), inner_smul_left, p2 _ (RealWhittakerUniqueness.isContinuousCompactSupport_of_smoothTest (t a ta))] at this
  simpa using this.symm
theorem du (U : MatrixDatumUniqueness) (W W' : Type) [Fintype W] [Fintype W'] (n : ℕ) : WhittakerFunctionalUniqueness₃ W W' n := by
  borelize (ArchimedeanGL₂ W W' n)
  have := isMulRightInvariant_archimedeanGL (Measure.haar : Measure (ArchimedeanGL₂ W W' n))
  exact bridge U (archimedeanGLMatrixData W W' n) Measure.haar fun u hu =>
    ⟨(matrixData_unitriangular_iff.1 hu).inv, (chi_inv (matrixData_unitriangular_iff.1 hu)).trans (chi_eq u).symm⟩
end LocalHarmonicAnalysis.StrongMultiplicityOne₂
end
end
