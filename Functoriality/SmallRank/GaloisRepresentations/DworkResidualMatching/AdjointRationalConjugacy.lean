import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Defs
import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.BrauerNesbittIrreducible
import Functoriality.SmallRank.EtaleCohomology.DworkFamily.DiagonalHypersurfaceVanishing
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily.R
namespace K
open PolarisedDeformation C.ProjectiveNormaliserDeterminant

section fix
variable {n : ℕ} {F : Type} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]

lemma smul_val (μ : Fˣ) (M : GL (Fin n) F) : (sc n F μ * M).val = (μ : F) • M.val := by
  rw [Units.val_mul, sc_val, Matrix.smul_mul, one_mul]

lemma isProjRational_iff (M : GL (Fin n) F) :
    IsProjRational p M ↔ ∃ μ : Fˣ, Phi p n F (sc n F μ * M) = sc n F μ * M := by
  constructor
  · rintro ⟨μ, h⟩
    exact ⟨μ, (fix_iff p _).1 (by rwa [smul_val])⟩
  · rintro ⟨μ, h⟩
    exact ⟨μ, by rw [← smul_val]; exact (fix_iff p _).2 h⟩

lemma isProjRational_mul {M M' : GL (Fin n) F} (h : IsProjRational p M) (h' : IsProjRational p M') : IsProjRational p (M * M') := by
  obtain ⟨μ, hμ⟩ := (isProjRational_iff M).1 h
  obtain ⟨ν, hν⟩ := (isProjRational_iff M').1 h'
  have e : sc n F (μ * ν) * (M * M') = (sc n F μ * M) * (sc n F ν * M') := by
    apply Units.ext
    rw [smul_val, Units.val_mul, Units.val_mul, Units.val_mul, smul_val, smul_val, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  refine (isProjRational_iff _).2 ⟨μ * ν, ?_⟩
  rw [e, map_mul, hμ, hν]

lemma isProjRational_inv {M : GL (Fin n) F} (h : IsProjRational p M) : IsProjRational p M⁻¹ := by
  obtain ⟨μ, hμ⟩ := (isProjRational_iff M).1 h
  have e : sc n F μ⁻¹ * M⁻¹ = (sc n F μ * M)⁻¹ := by
    rw [_root_.mul_inv_rev, map_inv]
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, ← map_inv, sc_val, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  refine (isProjRational_iff _).2 ⟨μ⁻¹, ?_⟩
  rw [e, map_inv, hμ]
end fix

variable {L : Fld} {S : Sg (kp L)} {n p : ℕ} [Fact p.Prime]

lemma step (A B : PolarisedRepWithAdjoint S L n (kl p))
    (hr : ∀ h, S.σ h ∈ Gal L → IsProjRational p (A.ρ h)) (hj : ∀ h, S.σ h ∉ Gal L → IsProjRational p (A.J h))
    (hr' : ∀ h, S.σ h ∈ Gal L → IsProjRational p (B.ρ h)) (hj' : ∀ h, S.σ h ∉ Gal L → IsProjRational p (B.J h))
    (sur : ∀ M : GL (Fin n) (kl p), IsProjRational p M → ∃ k, S.σ k = 1 ∧ ⇑(A.Ad k) = C.inn M.val)
    (h : FunctionFieldGaloisGroup (kp L)) : ∃ k, S.σ k = 1 ∧ A.Ad h = A.Ad k * B.Ad h := by
  by_cases hi : S.σ h ∈ Gal L
  · obtain ⟨k, hk, hA⟩ := sur (A.ρ h * (B.ρ h)⁻¹) (isProjRational_mul (hr h hi) (isProjRational_inv (hr' h hi)))
    refine ⟨k, hk, Equiv.ext fun x => ?_⟩
    have e := C.InnerOuterScalars.innerConj_mul_eq_comp (A.ρ h * (B.ρ h)⁻¹) (B.ρ h)
    rw [inv_mul_cancel_right] at e
    have e2 := congrFun e x
    rw [Equiv.Perm.mul_apply, A.adi h hi |> fun t => congrFun t x, hA, B.adi h hi]
    exact e2
  · obtain ⟨k, hk, hA⟩ := sur (A.J h * (B.J h)⁻¹) (isProjRational_mul (hj h hi) (isProjRational_inv (hj' h hi)))
    refine ⟨k, hk, Equiv.ext fun x => ?_⟩
    have e := C.InnerOuterScalars.innerAut_comp_outerAut (A.J h * (B.J h)⁻¹) (B.J h)
    rw [inv_mul_cancel_right] at e
    have e2 := congrFun e x
    rw [Equiv.Perm.mul_apply, A.adjoint_eq_outer h hi |> fun t => congrFun t x, hA, B.adjoint_eq_outer h hi]
    exact e2.symm
end K

end DworkFamily.R
