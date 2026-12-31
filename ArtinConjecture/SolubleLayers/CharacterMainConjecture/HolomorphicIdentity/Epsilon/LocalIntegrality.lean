import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExponentialDuality
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.Epsilon.HodgeStarRatio
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Local.BlochKatoSubspaces
noncomputable section
namespace ArtinSoluble.C.Mix.HolomorphicIdentity.EpsilonRatio
open PadicHodge (Qp Γ epsL)
open Rec Function
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] {A : Ab K 𝒢} {X Λ₀ Λ N 𝔽 : Type} [CommRing Λ₀] [CommRing Λ] [Fintype N] [DecidableEq N] [Field 𝔽]

variable (A X Λ₀ Λ N) in
structure Dat where
  φ : X → Λ →+* ℂ_[p]
  y : X → Λ₀ →+* Qp p
  j : Λ₀ →+* Λ
  hj : ∀ ξ a, φ ξ (j a) = algebraMap (Qp p) _ (y ξ a)
  ψ : X → Rec.Char p 𝒢
  μ : X → Γ p → (Qp p)ˣ
  loc : ∀ ξ, Loc10.IsLoc A (ψ ξ) (μ ξ)
  lift : ∀ f : iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K), ∃ c, ∀ ξ, φ ξ c = f.1 (ψ ξ)
  x : N → Γ p
  mem : ∀ n, x n ∈ K.fixingSubgroup
  r : N → Λ₀
  u : Γ p → N → Λ₀
  u_x : ∀ n, u (x n) = Pi.single n 1
  two : ∀ g : K.fixingSubgroup, ∃ w, ∀ ξ, y ξ (r ⬝ᵥ w) = μ ξ g - epsL g.1
  iff : ∀ ξ h, h ∈ P.Z1 K.fixingSubgroup (P.ofChar (μ ξ)) ↔ y ξ ∘ r ⬝ᵥ h ∘ x = 0 ∧ ∀ g ∈ K.fixingSubgroup, h g = y ξ ∘ u g ⬝ᵥ h ∘ x

namespace Dat
variable (D : Dat A X Λ₀ Λ N) (z : P.Roots p) (U : Unif p K) {m m' : ℕ} (s : Fin m → Γ p) (s' : Fin m' → Γ p) {ξ : X} {h : Γ p → Qp p}

abbrev Z (ξ : X) := P.Z1 K.fixingSubgroup (P.ofChar (D.μ ξ))
def co (h : Γ p → Qp p) (n : N) : ℂ_[p] := algebraMap (Qp p) _ (h (D.x n))
structure Reg (ξ : X) : Prop where
  wt : ∀ l, ∃ j : ℕ, P.wt (D.μ ξ) (s' l) = -j
  ind : ∀ i, ∃ h ∈ D.Z ξ, ∀ l, expStar z (D.μ ξ) (s' l) h = 0 ↔ l ≠ i

structure Pt where
  ξ : X
  k : Emb p K → ℤ
  c : Fin m → Γ p → Qp p
  Ω : Fin m → ℂ_[p]
  γ : ℂ_[p]
  V : Fin m' → N → ℂ_[p]
  reg : D.Reg z s' ξ
  exp : ∀ j, IsExpAt z K.fixingSubgroup (D.μ ξ) (s j) (c j) (Ω j)
  crit : Loc10.Crit A z U s s' (D.ψ ξ) k (fun j g => algebraMap (Qp p) _ (c j g) / Ω j) γ
  star : ∀ l, ∀ h ∈ D.Z ξ, V l ⬝ᵥ D.co h = expStar z (D.μ ξ) (s' l) h

variable {D z U s s'}

namespace Pt
variable (q : D.Pt z U s s')

def E (j : Fin m) : N → ℂ_[p] := (q.Ω j)⁻¹ • D.co (q.c j)
variable (hm : 0 < m) (hm' : 0 < m')
include hm hm'

end Pt

variable (hm : 0 < m) (hm' : 0 < m') (bij : Bijective (Sum.elim (Rec.emb K ∘ s) (Rec.emb K ∘ s'))) (e : Option (Fin m) ⊕ Option (Fin m') ≃ N)
include hm hm' bij

variable {d : K.fixingSubgroup × K.fixingSubgroup → Λ} (hd : ∀ ξ c, D.φ ξ (d c) = Loc10.den A (A.gal c.1) (A.gal c.2) (D.ψ ξ)) {tw : Λ →+* 𝔽}
  {x : Option (Fin m') → N → 𝔽} {e}
include hd

end Dat
end ArtinSoluble.C.Mix.HolomorphicIdentity.EpsilonRatio
