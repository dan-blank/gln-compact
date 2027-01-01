import ArtinConjecture.SolubleLayers.ZetaCocycles.StatementOneForm
import ArtinConjecture.SolubleLayers.PadicPeriods.BoundaryField
import ArtinConjecture.SolubleLayers.PadicPeriods.Hodge

noncomputable section

namespace ArtinSoluble.Z

open Filter Topology Ultra

variable {p : ℕ} [Fact p.Prime] {B : Base p} {L L₁ : LimitField p} {A : Type} [CommRing A]

structure Coeffs (B : Base p) where
  C : Type
  [field : NormedField C]
  [algebra : NormedAlgebra (PadicAlgCl p) C]
  bd : P.Boundary p C
  emb : C →+* Ultra ℂ_[p]
  norm_emb : ∀ c, ‖emb c‖ = ‖c‖
  emb_alg : ∀ a : PadicAlgCl p, emb (algebraMap _ C a) = algebraMap ℂ_[p] _ (a : ℂ_[p])
  range_j : ∀ z, (∃ a, emb (bd.j a) = z) ↔ ∃ c : ℕ → WittSubring p, HasLim (fun m => (c m : ℂ_[p])) z
  zeta : ∀ n, (bd.ζ n : ℂ_[p]) = B.ι (Complex.exp (2 * Real.pi * Complex.I / p ^ n))

attribute [instance] Coeffs.field Coeffs.algebra

abbrev Twist (L : LimitField p) : Type := L.toSubgroup →ₜ* (PadicAlgCl p)ˣ

abbrev Coords (L : LimitField p) (σ : Type) : Type := L.toSubgroup →ₜ* Multiplicative (σ → ℤ_[p])

def binom {σ : Type} (t : Coords L σ) (n : σ →₀ ℕ) (g : L.toSubgroup) : PadicAlgCl p :=
  algebraMap ℚ_[p] _ ((n.prod fun i k => Ring.choose ((t g).toAdd i) k : ℤ_[p]) : ℚ_[p])

def Base.loc (B : Base p) (g : GQ) (s : PadicHodge.Γ p) : GQ := Classical.epsilon fun h : GQ =>
  ∀ (x : Qb) (y : PadicAlgCl p), (y : ℂ_[p]) = B.ι (Qb.toC (g x)) → ((s y : PadicAlgCl p) : ℂ_[p]) = B.ι (Qb.toC (g (h x)))

open Classical in
def Base.wt (B : Base p) (χ : Twist L) (g : GQ) : PadicAlgCl p :=
  P.wt (fun s => if h : ofAbsGaloisRat p (B.loc g s) ∈ L then χ ⟨_, h⟩ else 1) 1

namespace Flip

variable (F : Flip B)

def mix : Set (Place p) := {w | ∃ v ∈ F.mixed, ∃ g, toAbsoluteGalois p g = 1 ∧ w = g • Place.ofQ p v}

structure InComp (k : GQ → Finset ℤ) (τ : GQ) (S : Set (Place p)) (a : GQ → ℤ) (χ : Twist L) : Prop where
  induces : F.Induces τ
  unr : UnrOut S χ
  X1 : ∀ g ∈ F.embeddingsOver₂ τ, B.wt χ g = a g ∧ ∀ i ∈ k g, i + a g ≤ 0
  X1' : ∀ g ∈ F.embeddingsOver₂ (Qb.conj * τ), B.wt χ g = a g ∧ ∀ i ∈ k g, 1 ≤ i + a g
  X2 : ∃ (M : OpenSubgroup GQ) (c : PadicAlgCl p), M ≤ F.k ∧ (∀ g ∈ L, toAbsoluteGalois p g ∈ M) ∧
    (∀ g : GQ, Qb.conj⁻¹ * (g * Qb.conj * g⁻¹) ∈ M) ∧
    ∀ g, F.Induces g → (∀ h ∈ M, B.wt χ (g * h) = B.wt χ g) ∧ B.wt χ g + B.wt χ (Qb.conj * g) = c

def MemTwistComponent (k : GQ → Finset ℤ) (τ : GQ) (S : Set (Place p)) (χ : Twist L) : Prop := ∃ a, F.InComp k τ S a χ

def IsCrit (τ : GQ) (π : ℕ → Form) (S' : ℕ → Set QPlace) (χ : Twist L) (π' : ℕ → Form) : Prop :=
  ∃ (χ' : ℕ → GQ → ℂ_[p]) (χ₀ : GQ → ℂ_[p]) (n : ℕ), 0 < n ∧
    IsFnSeq (fun g => algebraMap ℂ_[p] _ ((χ g : PadicAlgCl p) : ℂ_[p])) χ' ∧
    ∀ᶠ m in NatHyperfilter, IsChar (π m).G (S' m) (χ' m) ∧ (∀ g ∈ (π m).G, χ' m g ^ n = χ₀ g) ∧
      (π m).IsTwist B.ι (χ' m) (π' m) ∧ (π' m).Critical (F.type τ)

end Flip

namespace Family

variable (X : Family B L A) (𝒞 : Coeffs B)

def IsConst (b : A) (c : 𝒞.C) : Prop := ∀ x ∈ X.pts, x b = 𝒞.emb c

structure IsLin {J : Type} [NormedAddCommGroup J] [NormedSpace 𝒞.C J] (y : A → J) : Prop where
  finite : Module.Finite 𝒞.C J
  add : ∀ a b, y (a + b) = y a + y b
  smul : ∀ a b c, X.IsConst 𝒞 b c → y (b * a) = c • y a
  cont : ∀ r > 0, ∃ n : ℕ, ∀ a ∈ @IsLocalRing.maximalIdeal A _ X.isLocalRing ^ n, ‖y a‖ ≤ r

structure Flippable (F : Flip B) (k : GQ → Finset ℤ) : Prop where
  fixed : IsFixedField L.toSubgroup
  le_k : ∀ g ∈ L, toAbsoluteGalois p g ∈ F.k
  wt : ∀ x ∈ X.pts, ∀ᶠ m in NatHyperfilter, (X.π x m).wt = k
  unr : ∀ x ∈ X.pts, ∀ᶠ m in NatHyperfilter, ∀ v ∈ F.mixed, (X.π x m).Unr v
  algebraic : ∀ x ∈ X.pts, ∃ y : A →+* 𝒞.C, x = 𝒞.emb.comp y ∧ ∀ a, IsAlgebraic 𝒞.bd.j.range (y a)
  stable : ∀ x ∈ X.pts, ∀ y : A →+* 𝒞.C, X.IsLin 𝒞 y → RingHom.ker y = RingHom.ker x → 𝒞.emb.comp y ∈ X.pts

end Family

structure Flipped (X : Family B L A) (𝒞 : Coeffs B) (F : Flip B) (k : GQ → Finset ℤ) where
  flippable : X.Flippable 𝒞 F k
  e : ℕ → A
  e_null : ∀ n : ℕ, ∀ᶠ i in atTop, e i ∈ @IsLocalRing.maximalIdeal A _ X.isLocalRing ^ n
  θ : ℕ → GQ → Set (Place p) → (L.toSubgroup → PadicAlgCl p) →ₗ[PadicAlgCl p] 𝒞.C
  hol : ∀ τ S, IsLevel L S → X.S₀ ⊆ S → ∀ (σ : Type) [Fintype σ] (γ : Coords L σ) (χ : Twist L) a,
    UnrOut S γ → ∀ r : ℝ, 0 < r → r < 1 → ∃ M : ℝ, ∀ i (f : Cl L.toSubgroup (S \ F.mix) → PadicAlgCl p),
    Continuous f → (∀ g, ‖f g‖ ≤ 1) → ∃ s : MvPowerSeries σ 𝒞.C, P.ConvOn r s ∧
      (∀ n, ‖s.coeff n‖ * r ^ n.degree ≤ M) ∧
      ∀ ξ : P.Chars p σ, F.InComp k τ S a (χ * ξ.comp γ) → (∀ j, ‖P.coord ξ j‖ ≤ r) →
        θ i τ S (fun g => (χ * ξ.comp γ) g * f (toCl _ _ g)) = P.ev s ξ
  interp : ∀ τ S, F.Induces τ → IsLevel L S → X.S₀ ⊆ S → ∀ x ∈ X.pts, ∀ S' (χ : Twist L) π', IsSetSeq S S' →
    F.IsCrit τ (X.π x) S' χ π' → F.MemTwistComponent k τ S χ ∧
      HasLim (fun m => F.Val τ (π' m) (S' m)) (∑' i, 𝒞.emb (θ i τ S fun g => χ g) * x (e i))

namespace Flipped

variable {X : Family B L A} {𝒞 : Coeffs B} {F : Flip B} {k : GQ → Finset ℤ} (Θ : Flipped X 𝒞 F k)
  {J σ : Type} [NormedAddCommGroup J] [NormedSpace 𝒞.C J]

def val (y : A → J) (τ : GQ) (S : Set (Place p)) (χ : Twist L) (f : L.toSubgroup → PadicAlgCl p) : J :=
  ∑' i, Θ.θ i τ S (fun g => χ g * f g) • y (Θ.e i)

end Flipped

end ArtinSoluble.Z
