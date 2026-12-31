import Mathlib
import ZilberPink.Modular.Reduction.Statement
import ZilberPink.ModularCurves.JInvariant.ModularPolynomial
import ZilberPink.ModularCurves.GeneralField.Statements
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.LatticeOfCyclicSubgroup
import AbelianVarieties.IsogenyEstimate.Assembly.NormalClosureSymmetricSums
import AbelianVarieties.IsogenyEstimate.Velu.Part02
import AbelianVarieties.IsogenyEstimate.Lifting.Statements
import ZilberPink.ModularCurves.GeneralField.EmbeddingExtension
import ZilberPink.ModularCurves.LocalBranches.Germs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.Z.ArcsAndGenericRelations

open ZilberPinkModularCurves (ModRel IsCMValue ComplexZeroSet Qb)

noncomputable section

theorem aeval_mk {R : Type} [CommRing R] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) R))
    (F : MvPolynomial (Fin n) R) :
    MvPolynomial.aeval (fun i => Ideal.Quotient.mk p (MvPolynomial.X i)) F =
      Ideal.Quotient.mk p F := by
  have h : (MvPolynomial.aeval (fun i => Ideal.Quotient.mk p (MvPolynomial.X i)) :
      MvPolynomial (Fin n) R →ₐ[R] _) = Ideal.Quotient.mkₐ R p := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X, Ideal.Quotient.mkₐ_eq_mk]
  rw [h, Ideal.Quotient.mkₐ_eq_mk]

theorem c_side {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) [q.IsPrime] :
    ∃ (SC : Type) (_ : Finite SC) (g : SC → Fin n), Nat.card SC = ZilberPinkModular.transcendenceDimension q ∧
      AlgebraicIndependent ℂ (fun s => Ideal.Quotient.mk q (MvPolynomial.X (g s))) := by
  classical
  let xC : Fin n → MvPolynomial (Fin n) ℂ ⧸ q := fun i => Ideal.Quotient.mk q (MvPolynomial.X i)
  haveI : FaithfulSMul ℂ (MvPolynomial (Fin n) ℂ ⧸ q) :=
    (faithfulSMul_iff_algebraMap_injective ℂ _).2 (RingHom.injective _)
  haveI : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range xC)) (MvPolynomial (Fin n) ℂ ⧸ q) := by
    constructor
    intro a
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hmem : Ideal.Quotient.mk q F ∈ Algebra.adjoin ℂ (Set.range xC) := by
      rw [← aeval_mk, Algebra.adjoin_range_eq_range_aeval]
      exact ⟨F, rfl⟩
    exact isAlgebraic_algebraMap (⟨_, hmem⟩ : Algebra.adjoin ℂ (Set.range xC))
  obtain ⟨SC, hSC, hB⟩ := exists_isTranscendenceBasis_subset (R := ℂ) (Set.range xC)
  haveI : Finite SC := ((Set.finite_range xC).subset hSC).to_subtype
  have hdim : ZilberPinkModular.transcendenceDimension q = Nat.card SC := by
    unfold ZilberPinkModular.transcendenceDimension
    rw [← hB.cardinalMk_eq_trdeg]
    rfl
  let g : SC → Fin n := fun s => (hSC s.2).choose
  have hg : ∀ s, xC (g s) = s := fun s => (hSC s.2).choose_spec
  have h5 : (fun s => xC (g s)) = ((↑) : SC → MvPolynomial (Fin n) ℂ ⧸ q) := funext hg
  refine ⟨SC, inferInstance, g, hdim.symm, ?_⟩
  show AlgebraicIndependent ℂ (fun s => xC (g s))
  rw [h5]
  exact hB.1

end

end ZilberPinkModular.Z.ArcsAndGenericRelations
