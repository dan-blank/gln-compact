import ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.BigHeckeAlgebra
import ArtinConjecture.SolubleLayers.BoundaryPoints.Torus
import ArtinConjecture.SolubleLayers.BoundaryPoints.CocycleAlgebra.Values
import ArtinConjecture.SolubleLayers.Lagrangians.Identities
noncomputable section
namespace ArtinSoluble.D
open Lines Matrix Filter Polynomial
open PadicHodge (Qp)
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {D : Fields p} {Y : Data D} {C : Type} [NormedField C] [NormedAlgebra (Qp p) C]

variable (C) in
theorem exists_lsum : ∃ f : (ℕ → C) →ₗ[C] C, ∀ a, Summable a → f a = ∑' i, a i := by
  let M : Submodule C (ℕ → C) := ⟨⟨⟨{a | Summable a}, Summable.add⟩, summable_zero⟩, fun c _ h => Summable.const_smul c h⟩
  obtain ⟨f, hf⟩ := LinearMap.exists_extend (p := M)
    (⟨⟨fun a => ∑' i, a.1 i, fun a b => Summable.tsum_add a.2 b.2⟩, fun c a => tsum_mul_left⟩ : M →ₗ[C] C)
  exact ⟨f, fun a h => LinearMap.congr_fun hf ⟨a, h⟩⟩

def lsum : (ℕ → C) →ₗ[C] C := (exists_lsum C).choose

def frob (K : LimitField p) (w : Place p) : K.toSubgroup := Classical.epsilon fun φ => w.IsFrob K φ.1

variable (Y C) in
structure Zeta where
  bd : P.Boundary p C
  τ₀ : ZMod D.f
  e : D.TotallyRealLayer → ℕ → Y.𝕋
  e_null : ∀ L (n : ℕ), ∀ᶠ i in atTop, e L i ∈ IsLocalRing.maximalIdeal Y.𝕋 ^ n
  H : D.TotallyRealLayer → Place p → Y.𝕋[X]
  θ : ∀ L : D.TotallyRealLayer, ZMod D.f → Set (Place p) → ℕ → (L.G → Qp p) →ₗ[Qp p] C
  θB : ∀ L : D.TotallyRealLayer, (L.G → ℤ_[p]) → Set (Place p) → ℕ → (L.G → Qp p) →ₗ[Qp p] bd.F
  z : D.TotallyRealLayer → ℕ → Y.𝕋ˣ
  b : ∀ L : D.TotallyRealLayer, ℕ → L.G
  const : ∀ L : D.TotallyRealLayer, (L.G →* (Qp p)ˣ) → ℕ → Cˣ
  e₀ : ℕ

namespace Zeta
variable (Z : Zeta Y C) (L : D.TotallyRealLayer) (τ : ZMod D.f)

def val (y : Y.𝕋 → Qp p) (χ : L.G →* (Qp p)ˣ) (S : Set (Place p)) : (L.G → Qp p) →ₗ[Qp p] C :=
  (lsum.restrictScalars (Qp p)) ∘ₗ (LinearMap.pi fun i => y (Z.e L i) • Z.θ L τ S i) ∘ₗ
    LinearMap.mulLeft (Qp p) fun g => (χ g : Qp p)

def euler {R : Type} [CommRing R] (x : Y.𝕋 →+* R) (χ : L.G → R) (w : Place p) : R[X] :=
  ((Z.H L w).map x).comp (Polynomial.C (χ (frob L.K w)) * X)

def n (t : Idx) : ℕ := (Y.τ₁ - Z.τ₀).val + D.f * t.2.2

def scale (t : Idx) : C := (p : C) ^ (Z.n t * (Z.e₀ * L.K.toSubgroup.relIndex D.K))

variable {L} (𝒯 : Torus Y L) (s : Seq Y) (η : L.G →* (Qp p)ˣ)

def crit (t : Idx) : P.Chars p (Fin 𝒯.k) := 𝒯.θ Z.bd.toRoots (Z.n t) * (𝒯.ξ₀ * 𝒯.ξ Z.bd.toRoots t.2.1)

def flat : Sys L.K (Lim C) :=
  ⟨fun S => (Lim.mkₐ p).toLinearMap ∘ₗ LinearMap.pi fun t => Z.scale L t • Z.val L Y.τ₁ (s.x t.1) (𝒯.twist (Z.crit 𝒯 t) * η) S,
    Z.euler L ((Val p C).subtype.comp (s.val C)) (limChar C fun t => 𝒯.twist (Z.crit 𝒯 t) * η)⟩

def U : MatRep L.G (ZMod p) (Val p C) := (Y.rep L (s.val C)).twist (valChar C fun t => 𝒯.twist (Z.crit 𝒯 t) * η)

end Zeta

variable (Y) in
structure Formal {B : Type} [CommRing B] [Algebra (Qp p) B] (τ : ZMod D.f) (θ : ∀ L : D.TotallyRealLayer, (L.G →* (Qp p)ˣ) → Sys L.K B) :
    Prop where
  norm : ∀ L (𝒯 : Torus Y L), ∀ ξ ∈ 𝒯.X τ, ∀ η, L.IsReal η → (θ L (𝒯.twist ξ * η)).NormRel (𝒯.S ∪ L.ram η)
  artin : ∀ L (𝒯 : Torus Y L), ∀ ξ ∈ 𝒯.X τ, ∀ L' (h : L.Abelian L'), IsStep L.F L'.F ∨ UnramOutside L.K L'.K (pPlaces p) →
    ∀ T, IsLevel L.K T → 𝒯.S ⊆ T → ∀ l ∈ Tame L.K T,
      (θ L' ((𝒯.twist ξ).comp (Subgroup.inclusion (L.K_mono h.1)))).arc T (l ∘ Subgroup.inclusion (L.K_mono h.1)) =
        ∏ᶠ η ∈ L.chars L', (θ L (𝒯.twist ξ * η)).arc (T ∪ L.ram η) l
  invariant : ∀ L (𝒯 : Torus Y L), ∀ ξ ∈ 𝒯.X τ, ∀ L' (h : L.Abelian L') T, IsLevel L.K T → 𝒯.S ⊆ T →
    ∀ γ ∈ L.K, ∀ c : L'.G → L'.G, (∀ g, (c g : 𝔾 p) = γ * g * γ⁻¹) → ∀ F ∈ Fn (Tame L'.K T),
      (θ L' ((𝒯.twist ξ).comp (Subgroup.inclusion (L.K_mono h.1)))).m T (F ∘ c) =
        (θ L' ((𝒯.twist ξ).comp (Subgroup.inclusion (L.K_mono h.1)))).m T F

end ArtinSoluble.D
