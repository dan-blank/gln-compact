import Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
import ArtinConjecture.GaloisFields.LFunctions.EpsilonStability.Monomials
import ArtinConjecture.GaloisFields.LFunctions.LocalFactorComparison.EpsilonShift
import ArtinConjecture.GaloisFields.LFunctions.LocalFunctionalEquation.LaurentPolynomialOne
set_option autoImplicit false
open Polynomial LocalCorrespondence LocalCorrespondence.LF Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.expB
open ArtinGaloisProofs.LocalFactorComparisonTwist (q_ne_zero)
open ArtinGaloisProofs.a5_fac (q_gt)
open ArtinGaloisProofs.e_st (mulVec_mem_monodromy_invariants)
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem q_surj (x : LocalCorrespondence.LF) {t : ℂ} (ht : t ≠ 0) : ∃ s : ℂ, (x.q : ℂ) ^ (-s) = t := by
  have hl : Complex.log (x.q : ℂ) ≠ 0 := by
    intro h
    have e := Complex.exp_log (q_ne_zero x)
    rw [h, Complex.exp_zero] at e
    have e' : x.q = 1 := by exact_mod_cast e.symm
    have := q_gt x
    omega
  refine ⟨-(Complex.log t / Complex.log x.q), ?_⟩
  rw [neg_neg, Complex.cpow_def_of_ne_zero (q_ne_zero x),
    show Complex.log x.q * (Complex.log t / Complex.log x.q) = Complex.log t by field_simp]
  exact Complex.exp_log ht

theorem pow_shape (x : LocalCorrespondence.LF) (A N : ℕ) (s : ℂ) :
    (x.q : ℂ) ^ (-((((A : ℤ) + (N : ℤ) * 0 : ℤ) : ℂ) * s)) = ((x.q : ℂ) ^ (-s)) ^ A := by
  rw [show (-((((A : ℤ) + (N : ℤ) * 0 : ℤ) : ℂ) * s)) = (A : ℂ) * (-s) by push_cast; ring, Complex.cpow_nat_mul]

theorem detOn_ne (A : Mat n) (S : Submodule ℂ (Fin n → ℂ)) (hS : ∀ u ∈ S, A *ᵥ u ∈ S)
    (hA : ∀ u, A *ᵥ u = 0 → u = 0) : detOn A S ≠ 0 := by
  have hS' : ∀ a ∈ S, A.mulVecLin a ∈ S := hS
  rw [detOn, dif_pos hS']
  refine (((LinearMap.isUnit_iff_ker_eq_bot _).2 ?_).map (LinearMap.det (M := S) (A := ℂ))).ne_zero
  refine (Submodule.eq_bot_iff _).2 fun u hu => Subtype.ext ?_
  exact hA _ (congrArg Subtype.val (LinearMap.mem_ker.1 hu))

theorem smul_inj (V : WD x n) (Φ : x.W) {c : ℂ} (hc : c ≠ 0) : ∀ u, (c • V.ρ Φ) *ᵥ u = 0 → u = 0 := by
  intro u hu
  rw [Matrix.smul_mulVec, smul_eq_zero] at hu
  have h0 : V.ρ Φ *ᵥ u = 0 := hu.resolve_left hc
  have h1 : V.ρ Φ⁻¹ *ᵥ (V.ρ Φ *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
  rw [h0, Matrix.mulVec_zero] at h1
  exact h1.symm

theorem smul_stable (V : WD x n) (Φ : x.W) (c : ℂ) (S : Submodule ℂ (Fin n → ℂ))
    (hS : ∀ u ∈ S, V.ρ Φ *ᵥ u ∈ S) : ∀ u ∈ S, (c • V.ρ Φ) *ᵥ u ∈ S := fun u hu => by
  rw [Matrix.smul_mulVec]; exact S.smul_mem c (hS u hu)

theorem eps_zero_ne {a : ArtinMapFamily} {ε : EpsilonFactorFunction} (h : IsEps a ε) (D : Ms x) (V : WD x n) (Φ : x.W) :
    V.eps ε Φ D.ψ 0 ≠ 0 := by
  have h1 : V.tr * nrm 0 = V.tr := by
    funext w; simp [LocalCorrespondence.LF.nrm]
  have hc : -(x.q : ℂ) ^ (-(0 : ℂ)) ≠ 0 := by simp
  rw [LocalCorrespondence.WD.eps, h1]
  exact mul_ne_zero (h.ne x D n V)
    (div_ne_zero (detOn_ne _ _ (smul_stable V Φ (-(x.q : ℂ) ^ (-(0 : ℂ))) _ (ArtinGaloisProofs.e_st.inv_stable V Φ)) (smul_inj V Φ hc))
      (detOn_ne _ _ (smul_stable V Φ (-(x.q : ℂ) ^ (-(0 : ℂ))) _ (mulVec_mem_monodromy_invariants V Φ)) (smul_inj V Φ hc)))

end ArtinGaloisProofs.expB
