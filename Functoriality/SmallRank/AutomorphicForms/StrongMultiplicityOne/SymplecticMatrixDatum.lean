import Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.ArchimedeanGroup
import Functoriality.SmallRank.RealGroups.SmoothVectors.Hypotheses
import Functoriality.SmallRank.PadicGroups.GelfandKazhdan.BesselSupport
import Functoriality.SmallRank.AutomorphicForms.FlathSymplectic.WhittakerFunctional
section
open Set Filter Topology MeasureTheory Matrix
open scoped Matrix.Norms.Operator ComplexConjugate
noncomputable section
namespace LocalHarmonicAnalysis.StrongMultiplicityOne₂.X
open SymplecticTransfer IntertwinerWhittakerLemmas RealWhittakerUniqueness AdelicSymplecticBasics
open SymplecticTransfer.G1 (sg symplectic_inv_apply)
open GelfandKazhdan (ρ ρ_l ρ_r ρ_swap ρ_lt borelWeight_swap)
variable {W : Type} [Fintype W] {n : ℕ}
def th (x : Mat n ℝ) : Mat n ℝ := of fun a b => sg ℝ a * sg ℝ b * x b.swap a.swap
theorem th_eq (x : Mat n ℝ) : th x = -J (Fin n) ℝ * xᵀ * J (Fin n) ℝ := Matrix.ext fun a b => by
  rcases a with a | a <;> rcases b with b | b <;> simp [th, Matrix.J, Matrix.mul_apply, sg, Matrix.one_apply]
theorem lie {x : Mat n ℝ} : x * J (Fin n) ℝ + J (Fin n) ℝ * xᵀ = 0 ↔ th x = -x := by
  rw [th_eq, Matrix.neg_mul, Matrix.neg_mul, _root_.neg_inj]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [eq_neg_of_add_eq_zero_right h, Matrix.neg_mul, Matrix.mul_assoc, J_squared]; simp
  · conv_lhs => rw [← h, Matrix.mul_assoc, J_squared]
    rw [h]; simp
def ee : Fin n ⊕ Fin n → ℝ := Sum.elim (fun i => (-1) ^ (i : ℕ)) fun i => (-1) ^ (i : ℕ)
def Th (x : Matrix (Fin (n + n)) (Fin (n + n)) ℂ) : Matrix (Fin (n + n)) (Fin (n + n)) ℂ :=
  of fun i j => (sg ℝ ((ρ n).symm i) * sg ℝ ((ρ n).symm j) : ℝ) * x j.rev i.rev
theorem uni_mul {N : ℕ} {x y : Matrix (Fin N) (Fin N) ℂ} (h : Uni x) (h' : Uni y) : Uni (x * y) :=
  UniT.mul (u := GeneralLinearGroup.mkOfDetNeZero x (det_uni h)) (u' := GeneralLinearGroup.mkOfDetNeZero y (det_uni h')) h h'
end LocalHarmonicAnalysis.StrongMultiplicityOne₂.X
end
end
section
open Set Filter Topology MeasureTheory NormedSpace
open scoped Pointwise InnerProductSpace Matrix.Norms.Operator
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
variable {E : URep (ArchimedeanSymplecticGroup F n)}
end LocalHarmonicAnalysis.StrongMultiplicityOne₂.X
end
end
section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator ComplexConjugate InnerProductSpace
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
