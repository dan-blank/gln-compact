import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.Defs
import Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.HarrisTrickStatement
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CurveStepStatement
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.BigResidualImageStatement
import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Functoriality.SmallRank.GaloisRepresentations.Basics.CliffordLatticesPolarisations
import Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.GrothendieckQuasiUnipotence
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.X.T

def IsPolarisedOverField (p : ℕ) [Fact p.Prime] (F : Fld) {n : ℕ} (r : Rep n (Ol p)) : Prop :=
  ∀ g ∈ Gal F, eps p g ^ (n - 1) * (gen r g).val.trace = (gen r g⁻¹).val.trace

def QuadDesc : Prop := ∀ n : ℕ, n.Prime → n ≠ 2 → ∀ (p : ℕ) [Fact p.Prime] (F F' : Fld) [NumberField F] [NumberField F']
  [IsCMField F'] (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) (π' : Cusp F' (Fin n)), TR F → F ≤ F' → PolarisedDeformation.kp F' = F →
  IsRep (Gal F) r → IsPolarisedOverField p F r → Irr (Gal F') (gen r) → PolarisedDeformation.IsUnitaryConjSelfDual π' → π'.IsRegularAlgebraic → PolarisedDeformation.IsAttachedIntegerExponent π' ι (PolarisedDeformation.hf n) r →
  ∃ (π : Cusp F (Fin n)) (k : ℤ), π.Unitary ∧ π.IsRegularAlgebraic ∧ AutomorphyLifting.E.IsAttachedHalfExponent π ι k r

end DworkFamily.X.T
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.X.T

def quadSgn (p : ℕ) [Fact p.Prime] (F' : Fld) (g : G) : (Ol p)ˣ := if g ∈ Gal F' then 1 else -1

def QuadDescent : Prop := ∀ n : ℕ, n.Prime → n ≠ 2 → ∀ (p : ℕ) [Fact p.Prime] (F F' : Fld) [NumberField F]
  [NumberField F'] [IsCMField F'] (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) (π' : Cusp F' (Fin n)), TR F → F ≤ F' →
  PolarisedDeformation.kp F' = F → IsRep (Gal F) r → PolarisedDeformation.IsUnitaryConjSelfDual π' → π'.IsRegularAlgebraic → PolarisedDeformation.IsAttachedIntegerExponent π' ι (PolarisedDeformation.hf n) r →
  ∃ π : Cusp F (Fin n), π.Unitary ∧ π.IsRegularAlgebraic ∧ π.dual = π ∧ PolarisedDeformation.IsWeakBaseChangeOf π π'

def QuadSign : Prop := ∀ (p : ℕ) [Fact p.Prime] (F F' : Fld) [NumberField F] [NumberField F'] [IsCMField F']
  (ι : Ql p ≃+* ℂ), TR F → F ≤ F' → PolarisedDeformation.kp F' = F →
  ∃ (η : AutomorphicRepresentationsGL.Hecke F) (e' : ℤ), η.cusp.Unitary ∧ (∀ x, η.χ x ^ 2 = 1) ∧ AutomorphyLifting.E.IsAttachedHalfExponent η.cusp ι e' (PolarisedDeformation.c1 (quadSgn p F'))

end DworkFamily.X.T
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.X.T.PolarisationTwistHypotheses

variable {n p : ℕ} [Fact p.Prime]

theorem chr_mul {F : Fld} {θ : G → (Ol p)ˣ} (h : IsHom (Gal F) (PolarisedDeformation.c1 θ)) {a b : G} (ha : a ∈ Gal F)
    (hb : b ∈ Gal F) : θ (a * b) = θ a * θ b := by
  have := congrArg (fun M : GL (Fin 1) (Ol p) => M.val 0 0) (h a ha b hb)
  simp [PolarisedDeformation.c1, TensorProductLifting.dg] at this
  exact Units.ext this

theorem dg_const_val_eq_smul_one {A : Type} [CommRing A] (θ : G → Aˣ) (g : G) :
    (TensorProductLifting.dg (fun _ : Fin n => θ) g).val = (θ g : A) • (1 : Matrix (Fin n) (Fin n) A) := by
  ext i j
  simp [TensorProductLifting.dg, Matrix.diagonal_apply, Matrix.one_apply]

theorem tw_val {A : Type} [CommRing A] (r : Rep n A) (θ : G → Aˣ) (g : G) :
    (TensorProductLifting.tw r θ g).val = (θ g : A) • (r g).val := by
  simp [TensorProductLifting.tw, dg_const_val_eq_smul_one]

theorem tw_hom {F : Fld} {r : Rep n (Ol p)} {θ : G → (Ol p)ˣ} (hr : IsHom (Gal F) r)
    (hθ : IsHom (Gal F) (PolarisedDeformation.c1 θ)) : IsHom (Gal F) (TensorProductLifting.tw r θ) := by
  intro a ha b hb
  apply Units.ext
  rw [Units.val_mul, tw_val, tw_val, tw_val, hr a ha b hb, chr_mul hθ ha hb, Units.val_mul, Units.val_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem tw_unr {F : Fld} {P : Ideal Zb} {r : Rep n (Ol p)} {θ : G → (Ol p)ˣ} (hr : Unram F P r)
    (hθ : Unram F P (PolarisedDeformation.c1 θ)) : Unram F P (TensorProductLifting.tw r θ) := by
  intro g hg
  have h1 := congrArg (fun M : GL (Fin 1) (Ol p) => M.val 0 0) (hθ g hg)
  simp [PolarisedDeformation.c1, TensorProductLifting.dg] at h1
  apply Units.ext
  rw [tw_val, hr g hg, h1]
  simp

theorem tw_cont {F : Fld} {r : Rep n (Ol p)} {θ : G → (Ol p)ˣ} (hr : IsRep (Gal F) r)
    (hθ : IsRep (Gal F) (PolarisedDeformation.c1 θ)) : IsRep (Gal F) (TensorProductLifting.tw r θ) := by
  refine ⟨tw_hom hr.1 hθ.1, ?_⟩
  have h0 : ContinuousOn (fun g => algebraMap (Ol p) (Ql p) (θ g : Ol p)) (Gal F) := by
    have := ((continuous_apply (0 : Fin 1)).comp (continuous_apply (0 : Fin 1))).comp_continuousOn hθ.2
    refine this.congr fun g _ => ?_
    simp only [Function.comp_apply, gen, PolarisedDeformation.c1, TensorProductLifting.dg, Matrix.GeneralLinearGroup.map]
    rfl
  refine (h0.smul hr.2).congr fun g _ => ?_
  ext i j
  simp [gen, tw_val]

end DworkFamily.X.T.PolarisationTwistHypotheses
end
end
