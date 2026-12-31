import Mathlib
import AnabelianGeometry.Foundations.Statements.CurveModels.Covers
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def ExistsFrobeniusOfDegreeTwoMul : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (f : ℕ) (R : Type) [NormedCommRing R] (_P : HeightTwoPeriodRing k ρ f R),
  ∃ σ : Au l, IsIsometryFixingField k σ ∧ ∀ c : ℂ_[l], ‖c‖ ≤ 1 → ‖σ c - c ^ l ^ (2 * f)‖ < 1

def RationalPointMapEquivariant : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F]
    [Algebra Ω F] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C)
    (i : Fin M.n) (v : PtL a (M.Fb i)) (x2 x3 : F) (J : CoverHom E S), HasAffineCoordinates₂ v (M.red i x2) (M.red i x3) →
  (∀ σ, IsIsometryFixingField k σ → (τ σ).σ x2 = x2 ∧ (τ σ).σ x3 = x3) → IsInducedByPoint X E i v J → ∀ σ, IsIsometryFixingField k σ → J ∘ₗ S.V.g σ = E.V.g σ ∘ₗ J

theorem commute_of_isInSaturation {K W : Type} [Field K] [CharZero K] [AddCommGroup W] [Module K W] (L : AddSubgroup (Module.End K W))
    (g : Module.End K W) (hL : ∀ x ∈ L, g * x = x * g) (x : Module.End K W) (hx : IsInSaturation L x) : g * x = x * g := by
  obtain ⟨m, hm, hmem⟩ := hx
  have h := hL _ hmem
  rw [mul_smul_comm, smul_mul_assoc] at h
  have h2 : (m : K) • (g * x - x * g) = 0 := by
    rw [smul_sub, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, h, sub_self]
  have := (smul_eq_zero.1 h2).resolve_left (by exact_mod_cast hm)
  exact sub_eq_zero.1 this

end PadicSections.G.LocalCurveModels
