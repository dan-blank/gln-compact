import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.QuadraticCharacter.InducedTrivialSystem
import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.QuadraticCharacter.QuadraticExtension

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.QuadraticInductionParameterSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.ParameterBaseChange (ind_eq)
open GeneralLinearForms.Proofs₂.CharacterQuadraticExtension (q2)

theorem eul_map (a : Multiset ℂ) (d X : ℂ) : eulerFactorPolynomial (a.map (· * d)) X = eulerFactorPolynomial a (d * X) := by
  simp only [eulerFactorPolynomial, Multiset.map_map, Function.comp, mul_assoc]

theorem eul_sum {ι : Type} (t : Finset ι) (a : ι → Multiset ℂ) (X : ℂ) : eulerFactorPolynomial (∑ i ∈ t, a i) X = ∏ i ∈ t, eulerFactorPolynomial (a i) X := by
  induction t using Finset.induction_on with
  | empty => simp [eulerFactorPolynomial]
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, ← ih]; simp [eulerFactorPolynomial]

section
variable {k : Type} [Field k] [NumberField k]

theorem qs_add_real (v : Pl k) (s : ℂ) (x : ℝ) : qs v (s + x) = qs v s * ((q v ^ (-x) : ℝ) : ℂ) := by
  have h0 : (0 : ℝ) < q v := by linarith [q2 v]
  unfold qs
  rw [ofReal_cpow h0.le, neg_add, cpow_add _ _ (by exact_mod_cast h0.ne')]
  push_cast; rfl

theorem prodE (T : Finset (Pl k)) {r : ℕ} (a : Fin r → Sys k) (x : Fin r → ℝ) (c : Sys k) (d : Pl k → ℂ) (E : Fin r → Pl k → ℂ → ℂ) (H : Fin r → ℂ → ℂ)
    (hc : ∀ v ∉ T, c v = ∑ i, (a i v).map fun z : ℂ => z * (q v ^ (-x i) : ℝ)) (hE : ∀ i, ∀ v ∉ T, ∀ X, E i v X = eulerFactorPolynomial (a i v) (d v * X))
    (hH : ∀ i, IsEuler T (E i) (H i)) (s : ℂ) (hs : ∀ i, 2 < (s + x i).re) : LR T c d s (∏ i, H i (s + x i)) := by
  unfold LR
  have := hasProd_prod (s := Finset.univ) (fun i _ => hH i (s + x i) (hs i))
  refine this.congr_fun ?_ |> fun h => h
  intro u
  rw [hc u.1 u.2, eul_sum, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hE i u.1 u.2, eul_map, qs_add_real]
  congr 2; ring

end

end GeneralLinearForms.Proofs₂.QuadraticInductionParameterSum
