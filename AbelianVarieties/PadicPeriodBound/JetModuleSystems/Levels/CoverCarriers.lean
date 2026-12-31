import AbelianVarieties.PadicPeriodBound.JetModuleSystems.Levels.AmbientsPlaces

open Filter Topology Matrix Fintype NumberField Metric
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MumfordTateTateForms.AH
open JetTheory (NameSampleSpace Ren coord iv nm FZ)
open MumfordTateTateForms.V (UniversalCover₂)
open MumfordTateTateForms.N (mx)
open MumfordTateTateForms.AS (Ser Aux CentreVariables cv hd)
open PeriodBoundJetGap (Fld)
local notation "ℤi" => GaussianInt
variable {m n k l : ℕ} {Δ : Fam m n k} {A : Arith} {T : Δ.Tower l} {x : UniversalCover₂ Δ.x}
open MumfordTateTateForms.AW (VI)
def zm {w : ℕ} (𝒮 : U.PrimeJetSystems A w) (q : Nat.Primes) (t a b : ℝ) {σ : Type} [Fintype σ] (d : σ → ℕ) (V : σ → NameSampleSpace → ℤ) : (A.res q).M.F :=
  if h : ∃ E : σ → NameSampleSpace → ZMod (q.1 ^ w), U.Hat t E V then U.zs 𝒮 q t a b d h.choose else 0
namespace Cx
variable (c : Cx A T x)
abbrev pw {c : Cx A T x} (v : Win c.F) (i j : ℕ) : ℕ := (v j).p.1 ^ i

section
variable {c} (v : Win c.F) {σ : Type} [Fintype σ]
def zq (j : ℕ) (d : σ → ℕ) (V : σ → NameSampleSpace → ℤ) := zm c.𝒮 (v j).p (c.lg j) (c.a₀ j) (c.sc 4 j) d V
variable (c)
end
structure CommutativeCoefficients (R : ℕ → Type) [∀ j, CommRing (R j)] where
  ν : ExponentialSizeIndexSets c.b
  𝔞 : ℕ → Type
  [ring : ∀ j, CommRing (𝔞 j)]
  r : ∀ j, 𝔞 j →+* Matrix (ν.ι j) (ν.ι j) (R j)
attribute [instance] CommutativeCoefficients.ring
variable {c}
variable (c)
end Cx

end JetModuleSystems.S
