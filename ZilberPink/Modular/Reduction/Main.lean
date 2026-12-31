import Mathlib
import ZilberPink.Modular.Statement
import ZilberPink.Modular.Reduction.Statement
import ZilberPink.ModularCurves.Defs
import ZilberPink.ModularCurves.JInvariant.ModularPolynomial
import ZilberPink.ModularCurves.GeneralField.Statements
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.LatticeOfCyclicSubgroup
import AbelianVarieties.IsogenyEstimate.Assembly.NormalClosureSymmetricSums
import AbelianVarieties.IsogenyEstimate.Velu.Part02
import AbelianVarieties.IsogenyEstimate.Lifting.Statements
import ZilberPink.ModularCurves.GeneralField.EmbeddingExtension
import ZilberPink.Modular.AxSchanuel.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.Z.MainReduction₂

open ZilberPinkModularCurves (ModRel IsCMValue ComplexZeroSet)
open Classical

theorem exists_dep {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℂ)) {m : ℕ} (e : Fin m → Fin n)
    (S : Finset (Fin m)) (hS : S.card = ZilberPinkModular.transcendenceDimension p + 1) :
    ∃ G : MvPolynomial S ℂ, G ≠ 0 ∧ MvPolynomial.rename (fun a : S => e a) G ∈ p := by
  by_contra hcon
  have hcon' : ∀ G : MvPolynomial S ℂ, G ≠ 0 → MvPolynomial.rename (fun a : S => e a) G ∉ p :=
    fun G hG hmem => hcon ⟨G, hG, hmem⟩
  have key : ∀ G : MvPolynomial S ℂ,
      MvPolynomial.aeval (fun a : S => Ideal.Quotient.mkₐ ℂ p (MvPolynomial.X (e a))) G =
        Ideal.Quotient.mkₐ ℂ p (MvPolynomial.rename (fun a : S => e a) G) := by
    intro G
    calc MvPolynomial.aeval (fun a : S => Ideal.Quotient.mkₐ ℂ p (MvPolynomial.X (e a))) G
        = MvPolynomial.aeval ((fun i => Ideal.Quotient.mkₐ ℂ p (MvPolynomial.X i)) ∘
            fun a : S => e a) G := rfl
      _ = MvPolynomial.aeval (fun i => Ideal.Quotient.mkₐ ℂ p (MvPolynomial.X i))
            (MvPolynomial.rename (fun a : S => e a) G) := (MvPolynomial.aeval_rename _ _ _).symm
      _ = Ideal.Quotient.mkₐ ℂ p (MvPolynomial.rename (fun a : S => e a) G) := by
          rw [← MvPolynomial.comp_aeval, AlgHom.comp_apply, MvPolynomial.aeval_X_left_apply]
  have hind : AlgebraicIndependent ℂ
      (fun a : S => Ideal.Quotient.mkₐ ℂ p (MvPolynomial.X (e a))) := by
    rw [algebraicIndependent_iff]
    intro G hG
    by_contra hne
    apply hcon' G hne
    rw [key, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hG
    exact hG
  have h1 := hind.cardinalMk_le_trdeg
  have htr : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ p) ≤ n := by
    have h3 : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ p) ≤
        Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ) :=
      trdeg_le_of_surjective (Ideal.Quotient.mkₐ ℂ p) Ideal.Quotient.mk_surjective
    have h4 : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ) = n := by
      rw [MvPolynomial.trdeg_of_isDomain]
      simp
    rwa [h4] at h3
  rw [Cardinal.mk_coe_finset] at h1
  have h5 := Cardinal.toNat_le_toNat h1 (lt_of_le_of_lt htr Cardinal.natCast_lt_aleph0)
  rw [Cardinal.toNat_natCast] at h5
  unfold ZilberPinkModular.transcendenceDimension at hS
  omega

end ZilberPinkModular.Z.MainReduction₂
