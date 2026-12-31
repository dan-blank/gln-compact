import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.BigResidualImageStatement
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CurveStepStatement
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.Q
open PolarisedDeformation DworkFamily DworkFamily.F

def PSq {n : ℕ} {K : Type} [Field K] (q : ℕ) (M : GL (Fin n) K) : Prop :=
  ∃ μ : Kˣ, C.Fix q ((μ : K) • M.val) ∧ ∃ x : K, x ^ q = x ∧ x ^ n = ((μ : K) • M.val).det

def FamSq {N n u p : ℕ} [Fact p.Prime] {jp : Qb →+* Ql p} {Jp : Jac p jp} (Fp : Fam N n u p jp Jp) (q : ℕ)
    (L : Fld) : Prop :=
  ∃ Y : GL (Fin n) (kl p), (∀ g, ScalesParameterByRootOfUnity N n u g → ∃ μ : (kl p)ˣ,
    C.Fix q ((μ : kl p) • (Y⁻¹.val * (Fp.rhob g).val * Y.val))) ∧
    (∀ A : GL (Fin n) (kl p), C.Fix q A.val → A.val.det = 1 → ∃ g, Geo g ∧
      C.inn (Fp.rhob g).val = C.inn (Y.val * A.val * Y⁻¹.val)) ∧
    ∀ g σ, Over g σ → σ ∈ Gal L → ScalesParameterByRootOfUnity N n u g → ∃ k, Geo k ∧ PSq q (Y⁻¹ * Fp.rhob g * (Fp.rhob k)⁻¹ * Y)

end DworkFamily.Q
end
end
