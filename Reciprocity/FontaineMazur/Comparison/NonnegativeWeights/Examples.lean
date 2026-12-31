import Reciprocity.FontaineMazur.Comparison.NonnegativeWeights.Weights

open NumberField IsDedekindDomain Polynomial Matrix Filter TensorProduct FontaineMazurTheory.Checks.DeRhamExamples
open FontaineMazurTheory.Checks.ArtinExamples (ramified)
open FontaineMazurTheory.Checks.TateTwistExamples (chi chi_frob exists_frob frob_iff NoSubspace Hypotheses)
open scoped FontaineMazurTheory.Checks.TateTwistExamples

noncomputable section

namespace FontaineMazurTheory.Checks.NonnegWeightExamples

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {F : Type} [Field F] [NumberField F] {r : ℕ}
  {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)}

variable (F ℓ) in
def powers (k : Fin r → ℤ) : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ) :=
  MonoidHom.toHomUnits
    { toFun := fun σ => diagonal fun i => algebraMap ℚ_[ℓ] _ (((chi F ℓ σ).val : ℚ_[ℓ]) ^ k i)
      map_one' := by simp
      map_mul' := fun σ τ => by simp [mul_zpow] }

theorem localRep_powers (e : AlgebraicClosure F →+* PadicAlgCl ℓ) (k : Fin r → ℤ) (g i x) :
    localRep e (powers ℓ F k) g (Pi.single i x) = localChi e g ^ k i • Pi.single i x := by
  rw [← Pi.single_smul, Algebra.smul_def]
  exact diagonal_mulVec_single _ _ _

end FontaineMazurTheory.Checks.NonnegWeightExamples
