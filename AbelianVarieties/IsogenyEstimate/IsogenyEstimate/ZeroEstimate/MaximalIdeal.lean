import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.ZeroEstimate.DerivationWords
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.ZeroEstimate.TaylorRingHom

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.GradedShiftVanishing

open IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.Z

noncomputable section

section Points

variable {l : ℂ} (Λ : Lat l)

theorem psi_castAdd (z : Fin 4 → ℂ) (i : Fin 4) : Λ.psi z (Fin.castAdd 4 i) = Λ.xz i (z i) := by
  unfold Lat.psi
  exact Fin.addCases_left _

theorem psi_natAdd (z : Fin 4 → ℂ) (i : Fin 4) : Λ.psi z (Fin.natAdd 4 i) = Λ.yz i (z i) := by
  unfold Lat.psi
  exact Fin.addCases_right _

def AvoidedTranslates (v γ p1 : Fin 4 → ℂ) (Γ : Finset (Fin 4 → ℂ)) (i : Fin 4) : Finset ℂ :=
  insert (-v i) (insert (γ i + p1 i)
    (Γ.image (fun g => γ i - g i) ∪ Γ.image (fun g => 2 * p1 i + γ i + g i)))

variable (p : Ideal Pol) {J : Finset (Fin 4)} (h : IsCompl (cS J) (Stab Λ p))
  (Γ : Finset (Fin 4 → ℂ)) (p1 γ la : Fin 4 → ℂ)

open Classical in
def fac (i : Fin 4) (t : ℂ) : Pol :=
  if xv i - MvPolynomial.C (Λ.xz i t) ∈ p then 1 else xv i - MvPolynomial.C (Λ.xz i t)

def eP : Pol := ∏ i : Fin 4, ∏ t ∈ AvoidedTranslates (la - γ) γ p1 Γ i, fac Λ p i t

theorem lift (hon : WeierstrassPairSurjective) (hcurv : productCurveIdeal Λ ≤ p) (P : Fin 8 → ℂ)
    (hP : P ∈ MvPolynomial.zeroLocus ℂ p) :
    ∃ z' : Fin 4 → ℂ, (∀ i, z' i ∉ (Λ.blk i).lattice) ∧ Λ.psi z' = P := by
  have key : ∀ i : Fin 4, ∃ z : ℂ, z ∉ (Λ.blk i).lattice ∧
      PeriodPair.weierstrassP (Λ.blk i) z = P (Fin.castAdd 4 i) + a2 l / 3 ∧
      PeriodPair.derivWeierstrassP (Λ.blk i) z = 2 * P (Fin.natAdd 4 i) := by
    intro i
    have hc := (MvPolynomial.mem_zeroLocus_iff.mp hP) _ (hcurv (Ideal.subset_span ⟨i, rfl⟩))
    simp only [map_sub, map_pow, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      AlgHom.commutes, yv, xv, MvPolynomial.aeval_X, Lat.fc, shiftedWeierstrassCubic, Algebra.algebraMap_self,
      RingHom.id_apply] at hc
    exact hon (Λ.blk i) _ _ (by linear_combination 4 * hc)
  choose z' hz' using key
  refine ⟨z', fun i => (hz' i).1, ?_⟩
  funext k
  refine Fin.addCases (m := 4) (n := 4) (fun i => ?_) (fun i => ?_) k
  · rw [psi_castAdd]
    simp only [Lat.xz, (hz' i).2.1]
    ring
  · rw [psi_natAdd]
    simp only [Lat.yz, (hz' i).2.2]
    ring

end Points

end

end IsogenyEstimate.TranscendenceArgument.GradedShiftVanishing
