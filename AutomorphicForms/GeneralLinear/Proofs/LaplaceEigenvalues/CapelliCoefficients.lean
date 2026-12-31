import AutomorphicForms.GeneralLinear.GodementJacquet.SphericalSquareEstimates
import ArtinConjecture.GaloisFields.Families.InvariantForms.BurnsideSymmetricFunctions
import AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.CapelliOperator.Casimir

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.LaplaceCasimirEigenvalue
open ArtinGaloisProofs.f7_71 (esymm_big)
open GeneralLinearForms.GodementJacquet.CapelliIntertwining (ElementaryDerivative SmoothFunctionSubmodule₂ cap_eq ev_apply)
open GeneralLinearForms.GodementJacquet.CasimirEigenvalue₂ (ShiftedElementaryDerivative)
open GeneralLinearForms.GodementJacquet
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem cas (h1 : ConverseTheoremPreliminaries.St_r1) (h2 : ColumnDeterminantCoefficients₂) (n : ℕ) (f : GL (Fin n) ℝ → ℂ) (l : Multiset ℂ) (hI : InfAt (MonoidHom.id _) f l) (x : GL (Fin n) ℝ) :
    ∑ a, wd [(a, a)] f x = l.sum * f x ∧ ∑ a, ∑ b with a < b, (wd [(a, a), (b, b)] f x - wd [(b, a), (a, b)] f x) +
      ∑ a, (GeneralLinearForms.GodementJacquet.CasimirEigenvalue₂.cc n a : ℂ) * wd [(a, a)] f x = (l.esymm 2 - (GeneralLinearForms.GodementJacquet.CasimirEigenvalue₂.rr n : ℂ)) * f x := by
  obtain ⟨hc, hs, hcap⟩ := hI
  obtain ⟨T, hT, -, hT1, hT2⟩ := h2 (Module.End ℂ (SmoothFunctionSubmodule₂ h1 n)) n (ElementaryDerivative h1 n) (ShiftedElementaryDerivative h1 n) (fun _ _ => rfl)
  have hco := GeneralLinearForms.GodementJacquet.CasimirEigenvalue₂.coef n l hc (fun i => (T i ⟨f, hs⟩).1 x) (f x) (fun u => by
    rw [← hcap u x]
    refine Eq.trans ?_ (cap_eq h1 n u ⟨f, hs⟩ x).symm
    rw [hT u, ← ev_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => rfl)
  have k1 : (T 1 ⟨f, hs⟩).1 x = ∑ a, wd [(a, a)] f x := by
    rw [hT1, ← ev_apply, map_sum]
    simp only [ev_apply, GeneralLinearForms.GodementJacquet.CasimirEigenvalue₂.ev1, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [← Complex.ofReal_sum, GeneralLinearForms.GodementJacquet.CasimirEigenvalue₂.rho_sum, Complex.ofReal_zero, zero_mul, add_zero]
  have k2 : (T 2 ⟨f, hs⟩).1 x = ∑ a, ∑ b with a < b, (wd [(a, a), (b, b)] f x - wd [(b, a), (a, b)] f x) +
      ∑ a, (GeneralLinearForms.GodementJacquet.CasimirEigenvalue₂.cc n a : ℂ) * wd [(a, a)] f x + (GeneralLinearForms.GodementJacquet.CasimirEigenvalue₂.rr n : ℂ) * f x := by
    rw [hT2, ← ev_apply, map_sum, ← GeneralLinearForms.GodementJacquet.CasimirEigenvalue₂.comb]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [ev_apply, GeneralLinearForms.GodementJacquet.CasimirEigenvalue₂.ev2 h1 n a b (Finset.mem_filter.1 hb).2]
  have g1 : (T 1 ⟨f, hs⟩).1 x = l.esymm 1 * f x := by
    rcases Nat.lt_or_ge n 1 with h | h
    · rw [esymm_big l (j := 1) (by omega), zero_mul, k1]
      exact Finset.sum_eq_zero fun a _ => absurd a.2 (by omega)
    · exact hco 1 h
  have g2 : (T 2 ⟨f, hs⟩).1 x = l.esymm 2 * f x := by
    rcases Nat.lt_or_ge n 2 with h | h
    · rw [esymm_big l (j := 2) (by omega), zero_mul, hT2, ← ev_apply, map_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [map_sum]
      refine Finset.sum_eq_zero fun b hb => ?_
      have := Fin.lt_def.1 (Finset.mem_filter.1 hb).2
      have := b.2
      omega
    · exact hco 2 h
  refine ⟨by rw [← k1, g1, GeneralLinearForms.GodementJacquet.CasimirEigenvalue₂.es1], ?_⟩
  rw [sub_mul, ← g2, k2]
  ring

end GeneralLinearForms.Proofs₂.LaplaceCasimirEigenvalue
