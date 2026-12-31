import ArtinConjecture.SolubleLayers.BoundaryPoints.Chebotarev
import ArtinConjecture.SolubleLayers.BoundaryPoints.CocycleAlgebra.Values
noncomputable section
namespace ArtinSoluble.D
open Filter Lines Matrix Module IsLocalRing Polar
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {g : 𝔾 p} {ν R κ : Type} [Fintype ν] [DecidableEq ν] [CommRing R] [Field κ]

def fq (K : LimitField p) (ℓ : ν → R) (q : Marked p) : (K.toSubgroup → ν → R) →ₗ[R] R :=
  comp ℓ ∘ₗ LinearMap.proj (inK K.toSubgroup q.φ)

structure IsClasses (ρ : MatRep K.toSubgroup ν κ) (A : Submodule κ (K.toSubgroup → ν → κ)) (k : ℕ) : Prop where
  le : A ≤ Z1 ρ κ
  steady : ∀ a ∈ A, Steady a
  disj : ∀ a ∈ A, a ∈ LinearMap.range (cobd ρ.lin) → a = 0
  finite : FiniteDimensional κ A
  rank : finrank κ A = k

variable (ρ ρ' : MatRep K.toSubgroup ν R) (L : Set (Marked p)) (ℓ e : ν → R) (D : Finset (Marked p) → R)

def Corank [IsLocalRing R] (J : Finset (Marked p)) (k : ℕ) : Prop :=
  ∃ A B, IsClasses (ρ.map (residue R)) A k ∧ IsClasses (ρ'.map (residue R)) B k ∧ ∃ X ∈ fresh p,
    ∀ Q : Finset (Marked p), (∀ q ∈ Q, q ∈ X ∩ L) → Distinct K Q → Q.card = k →
      (∀ a ∈ A, (∀ q ∈ Q, fq K (residue R ∘ ℓ) q a = 0) → a = 0) →
      (∀ b ∈ B, (∀ q ∈ Q, fq K (residue R ∘ e) q b = 0) → b = 0) → IsUnit (D (J ∪ Q))

def Adjugate (J : Finset (Marked p)) : Prop :=
  (∃ᶠ q in fresh p, q ∈ L ∧ IsUnit (D (insert q J))) →
    ∃ a ∈ Z1 ρ R, ∃ b ∈ Z1 ρ' R, Steady a ∧ Steady b ∧
      ∀ᶠ w in fresh p, w ∈ L → D J ∣ D (insert w J) - fq K ℓ w a * fq K e w b

structure TwistSetting (c : IsConj K g) (Φ : Frame K.toSubgroup) (ζ ζ' : R) : Prop where
  θ : Φ.θ = c.θ
  eps : ∀ h ∈ Φ.H, eps p h = 1
  scalar : Φ.Scalar ρ ζ ζ'
  scalar' : Φ.Scalar ρ' ζ' ζ
  infinite : ∀ n, 0 < n → IsUnit (ζ ^ n - 1)
  one : ℓ ⬝ᵥ e = 1
  fix : ℓ ᵥ* ρ c.φ = ℓ
  fix' : e ᵥ* ρ' c.φ = e
  lines : ∀ h ∈ Φ.H, L ∈ near K (h * c.φ : K.toSubgroup)

variable {ρ ρ' L ℓ e D} {c : IsConj K g} {Φ : Frame K.toSubgroup} {ζ ζ' : R} {J : Finset (Marked p)} {k : ℕ}

theorem Corank.isUnit [IsLocalRing R] (h : Corank ρ ρ' L ℓ e D J 0) : IsUnit (D J) := by
  obtain ⟨A, B, hA, hB, X, -, h⟩ := h
  have := hA.finite; have := hB.finite
  simpa using h ∅ (by simp) (by simp [Distinct]) rfl (by simp [Submodule.finrank_eq_zero.1 hA.rank])
    (by simp [Submodule.finrank_eq_zero.1 hB.rank])

end ArtinSoluble.D
