import Mathlib
import ZilberPink.UniversalFamily.CoversAndMonodromy.Representations
import ZilberPink.UniversalFamily.Hypotheses.Part01
import ZilberPink.Siegel.AxSchanuel.Statements.Part06
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace HypothesesPart1.AS
open Matrix Complex Filter Topology Metric SiegelZilberPink SiegelZilberPink.AxSchanuelOnArc
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {G g r : ℕ} {m : Type} [Fintype m]
def XL (U : Unif G m) (β : ℂ → SymmetricCoordinateSpace G) : Prop := AnalyticOnNhd ℂ β UpperHalfPlaneSet₃ ∧ Set.MapsTo β UpperHalfPlaneSet₃ U.Ω ∧
  ∃ C : ℝ, ∀ u ∈ UpperHalfPlaneSet₃, ‖U.x (β u)‖ ≤ C * Real.exp (C * u.im)
def Tame (U : Unif G m) (φ : SymmetricCoordinateSpace G → ℂ) : Prop := ∀ β, XL U β → Expo fun u => φ (β u)
def Zcl (U : Unif G m) (P : Ideal (MvPolynomial m ℂ)) : Prop := P.IsPrime ∧ MvPolynomial.zeroLocus ℂ P = U.x '' U.Ω
def Sep (U : Unif G m) : Prop := ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → ∃ γ ∈ U.Γ, v' = actV γ v
structure MU (U : Unif (g + r) m) : Prop where
  inP : ∀ γ ∈ U.Γ, InP γ ∧ (Cong 4 (pur γ.1) 1 ∨ Cong 4 (pur γ.1) (-1))
  mem : ∀ v ∈ U.Ω, sym v ∈ mixed g r
  grow : ∃ C : ℝ, ∀ v ∈ U.Ω, ∀ i j, |(ss (sym v) i j).im| ≤ C * Real.log (2 + ‖U.x v‖)
  sep : Sep U
  conn : IsPreconnected U.Ω
structure Full (U : Unif G m) {v1 : SymmetricCoordinateSpace G} (C : Conn U v1) : Prop where
  all : C.W = U.Ω ∧ C.μ = 1
  sign : ∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω, C.Gt (actV γ v) = ε • (spR ℂ γ * C.Gt v)
  tame : ∀ i j, Tame U fun v => C.Gt v i j
  crd : ∀ k i j, ∃ n, ∀ v ∈ U.Ω, C.B k v i j = U.x v n
def Big {M : ℕ} (𝒯 : Finset (Finset (LevelCharacteristic g M))) (𝒰 : Finset (Kx g r M)) : Prop :=
  (∃ T ∈ 𝒯, ∀ c ∈ T, (none, c) ∈ 𝒰) ∧ ∀ o, ∃ c, (o, c) ∈ 𝒰
structure Cht (g r M L : ℕ) (c₀ : Kx g r M) where
  n : ℕ
  U : Unif (g + r) (Fin n)
  v1 : SymmetricCoordinateSpace (g + r)
  C : Conn U v1
  P : Ideal (MvPolynomial (Fin n) ℂ)
  ι : Kx g r M → Fin n
  mu : MU U
  full : Full U C
  zcl : Zcl U P
  gam : U.Γ = stb g r L
  rat : ∀ v ∈ U.Ω, co M (sym v) c₀ ≠ 0 ∧ ∀ k, U.x v (ι k) = F.rat (co M) c₀ (sym v) k
  cf : ∀ p, ∃ k, C.f p = ι k
end

end HypothesesPart1.AS
