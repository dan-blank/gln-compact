import AutomorphicForms.GeneralLinear.ArchimedeanConverse.RamifiedOperator
import AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SupercuspidalType.LocalEmbedding
import AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LaurentExpansion.DeterminantUnit

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestMeasureTypes
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

structure Loc (v : Pl k) (r : ℝ) (J : Subgroup (GL (Fin m) (v.adicCompletion k))) (c : GL (Fin m) (v.adicCompletion k) → ℂ) : Prop where
  cpt : IsCompact (J : Set (GL (Fin m) (v.adicCompletion k)))
  mul : ∀ x ∈ J, ∀ y ∈ J, c (x * y) = c x * c y
  abs : ∀ x ∈ J, ‖c x‖ = 1
  nh : {x | x ∈ J ∧ c x = 1} ∈ 𝓝 (1 : GL (Fin m) (v.adicCompletion k))
  uni : ∀ y ∈ J, Uni y → c y = psi (ev v (sup 0 y))
  par : ∀ i, 0 < i → i ≤ m → ∃ (t : (v.adicCompletion k)ˣ) (c' : ℂ), c' ≠ 1 ∧ ‖t.val - 1‖ ≤ r ∧ ‖t.val - 1‖ < 1 ∧
    ∀ o ∈ KO v m, o⁻¹ * blockScalarDiagonal i t * o ∈ J ∧ c (o⁻¹ * blockScalarDiagonal i t * o) = c'

theorem kc_dia_of_norm_sub_one_le (v : Pl k) (i : ℕ) (t : (v.adicCompletion k)ˣ) {ε : ℝ} (h0 : 0 ≤ ε) (h : ‖t.val - 1‖ ≤ ε) : IsCongruentOneWithin v ε (blockScalarDiagonal i t : GL (Fin m) _) := by
  intro a b
  show ‖((diagonal fun a : Fin m => if a.val < i then t.val else 1) - 1) a b‖ ≤ ε
  rw [Matrix.sub_apply]
  by_cases e : a = b
  · subst e
    rw [diagonal_apply_eq, one_apply_eq]
    split_ifs
    · exact h
    · simpa using h0
  · rw [diagonal_apply_ne _ e, one_apply_ne e]; simpa using h0

end GeneralLinearForms.Proofs₂.TestMeasureTypes
