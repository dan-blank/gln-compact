import Mathlib

namespace PadicSections.G.OrderBoundAtPoint

open Matrix

structure FrobeniusPsiRing where
  Γ : Type
  [cr : CommRing Γ]
  (p Q : ℕ)
  (π y : Γ)
  φ : Γ →+* Γ
  ψ : Γ →+ Γ
attribute [instance] FrobeniusPsiRing.cr
abbrev FrobeniusPsiRing.M (A : FrobeniusPsiRing) : Type := Matrix (Fin 2) (Fin 2) A.Γ
variable (A : FrobeniusPsiRing)
def FrobeniusPsiRing.IsAdmissibleFrobeniusRing : Prop := A.p.Prime ∧ (∃ a : ℕ, 1 ≤ a ∧ A.Q = A.p ^ a) ∧ IsDomain A.Γ ∧ (Ideal.span {A.π}).IsMaximal ∧ IsAdicComplete (Ideal.span {A.π}) A.Γ ∧
  A.π ∣ (A.p : A.Γ) ∧ (A.p : A.Γ) ≠ 0 ∧ A.φ A.π = A.π ∧ (∀ x, A.π ∣ A.φ x - x ^ A.Q) ∧ A.φ A.y = A.y ^ A.Q ∧ IsUnit A.y ∧
  (∀ x, ∃! c : Fin A.Q → A.Γ, x = ∑ i, A.φ (c i) * A.y ^ (i : ℕ)) ∧ ∀ (x : A.Γ) (i : ℕ), i < A.Q → A.ψ (A.φ x * A.y ^ i) = if i = 0 then x else 0
def IsLocalSubringWithParameter (R : Subring A.Γ) (t : A.Γ) : Prop := A.π ∈ R ∧ A.y ∈ R ∧ t ∈ R ∧ IsUnit t ∧ (∀ r ∈ R, t * r ≠ 1) ∧ (∀ r ∈ R, A.φ r ∈ R) ∧
  (∀ c : Fin A.Q → A.Γ, ∑ i, A.φ (c i) * A.y ^ (i : ℕ) ∈ R → ∀ i, c i ∈ R) ∧ (∀ x, A.π * x ∈ R → x ∈ R) ∧
  (∀ x, IsUnit x → ∃ (m m' : ℕ) (u : Rˣ), A.π ∣ t ^ m * x - t ^ m' * ((u : R) : A.Γ)) ∧ ∀ x, (∀ n : ℕ, ∃ r ∈ R, A.π ^ n ∣ x - r) → x ∈ R
def Lc (R : Subring A.Γ) (t : A.Γ) : Prop := IsLocalSubringWithParameter A R t ∧ (∀ r ∈ R, ∃ s ∈ R, A.φ r - r = t * s) ∧ ∀ (x : ℕ → A.Γ) (U : Ultrafilter ℕ), (∀ n, x n ∈ R) →
  ∃ z ∈ R, ∀ k : ℕ, ∀ᶠ n in (U : Filter ℕ), ∃ r ∈ R, ∃ s ∈ R, x n - z = A.π ^ k * r + t ^ k * s
def HasEntriesInSubring₂ (R : Subring A.Γ) (Φ : A.M) : Prop := ∀ i j, Φ i j ∈ R
def IsTriangularForm (Φ : A.M) (P : A.Mˣ) (b c : A.Γˣ) (B : A.Γ) : Prop := Φ * (P : A.M).map A.φ = (P : A.M) * !![(b : A.Γ), B; 0, (A.Q : A.Γ) * c]
def IsNormalTriangularForm (Φ : A.M) (P : A.Mˣ) (b c : A.Γˣ) (B : A.Γ) : Prop := IsTriangularForm A Φ P b c B ∧ A.ψ (B * ((b⁻¹ : A.Γˣ) : A.Γ)) = 0
def U0 : Prop := ∀ A : FrobeniusPsiRing, A.IsAdmissibleFrobeniusRing → ∀ (Φ : A.M) (u : A.Γˣ), Φ.det = (A.Q : A.Γ) * u → (∃ i j, IsUnit ((Φ * Φ.map A.φ) i j)) → ∃ P b c B, IsNormalTriangularForm A Φ P b c B
def IsPsiStableLatticeModPower (R : Subring A.Γ) (t : A.Γ) (c : A.Γˣ) (n : ℕ) (N : Submodule R A.Γ) : Prop := (∀ x, A.π ^ n * x ∈ N) ∧
  (∃ m : ℕ, t ^ m ∈ N ∧ ∀ x ∈ N, ∃ r ∈ R, A.π ^ n ∣ t ^ m * x - r) ∧ ∀ x ∈ N, A.ψ (x * ((c⁻¹ : A.Γˣ) : A.Γ)) ∈ N
def ForallCompactRationalPoint (P : ∀ (A : FrobeniusPsiRing) (_ : Subring A.Γ) (_ : A.Γ), Prop) : Prop := ∀ A : FrobeniusPsiRing, A.IsAdmissibleFrobeniusRing → ∀ R t, Lc A R t → P A R t
def IsPsiSurjectiveSubmodule (R : Subring A.Γ) (c : A.Γˣ) (D : Submodule R A.Γ) : Prop := D ≠ ⊥ ∧ (fun x => A.ψ (x * ((c⁻¹ : A.Γˣ) : A.Γ))) '' (D : Set A.Γ) = D
def L1 : Prop := ForallCompactRationalPoint fun A R t => ∀ c : A.Γˣ, (∀ n, ∃ N, IsPsiStableLatticeModPower A R t c n N) → ∃ D, IsPsiSurjectiveSubmodule A R c D ∧ ∀ n N, IsPsiStableLatticeModPower A R t c n N → D ≤ N
def IsIntegralTriangularMatrixData (R : Subring A.Γ) (Φ : A.M) (P : A.Mˣ) (b c : A.Γˣ) (B : A.Γ) : Prop :=
  HasEntriesInSubring₂ A R Φ ∧ (∃ Ψ, HasEntriesInSubring₂ A R Ψ ∧ Φ * Ψ = (A.Q : A.Γ) • (1 : A.M)) ∧ IsNormalTriangularForm A Φ P b c B
def pr (R : Subring A.Γ) (P : A.Mˣ) : Submodule R A.Γ := Submodule.span R {((P⁻¹ : A.Mˣ) : A.M) 1 0, ((P⁻¹ : A.Mˣ) : A.M) 1 1}
def L2 : Prop := ForallCompactRationalPoint fun A R t => ∀ Φ P b c B, IsIntegralTriangularMatrixData A R Φ P b c B → (∀ n, ∃ N, IsPsiStableLatticeModPower A R t c n N ∧ ∀ x ∈ N, ∃ z ∈ pr A R P, A.π ^ n ∣ x - z) ∧
  ∀ x, (∀ n : ℕ, ∃ z ∈ pr A R P, A.π ^ n ∣ x - z) → x ∈ pr A R P
def HasNonOrdinaryTrace (R : Subring A.Γ) (Φ : A.M) : Prop := ∀ r ∈ R, Φ.trace * r ≠ 1
def L3 : Prop := ForallCompactRationalPoint fun A R _ => ∀ Φ P b c B, IsIntegralTriangularMatrixData A R Φ P b c B → HasNonOrdinaryTrace A R Φ → ∀ D, IsPsiSurjectiveSubmodule A R c D → D ≤ pr A R P →
  B ≠ 0 ∧ ∃ x ∈ D, ∃ x' ∈ D, LinearIndependent R ![x, x']
def IsFrobeniusCompatibleDerivation (d : A.Γ →+ A.Γ) : Prop := (∀ x z, d (x * z) = x * d z + z * d x) ∧ d A.π = 0 ∧ d A.y = 1 ∧
  ∀ x, d (A.φ x) = (A.Q : A.Γ) * A.y ^ (A.Q - 1) * A.φ (d x)
def IsHorizontalFrobenius (d : A.Γ →+ A.Γ) (Φ N : A.M) : Prop := Φ.map d + N * Φ = ((A.Q : A.Γ) * A.y ^ (A.Q - 1)) • (Φ * N.map A.φ)
def IsKodairaSpencerForm (d : A.Γ →+ A.Γ) (N : A.M) (P : A.Mˣ) (B : A.Γ) (η : A.Γˣ) : Prop := ∃ (v : ℕ) (ω₁ ω₂ : A.Γ),
  (P : A.M).map d + N * (P : A.M) = (P : A.M) * !![ω₁, A.π ^ v * η; 0, ω₂] ∧ A.π ^ (v + 1) ∣ B
def D1 : Prop := ∀ A : FrobeniusPsiRing, A.IsAdmissibleFrobeniusRing → ∃ d, IsFrobeniusCompatibleDerivation A d ∧ (∀ d', IsFrobeniusCompatibleDerivation A d' → d' = d) ∧ ∀ R t, IsLocalSubringWithParameter A R t → ∀ r ∈ R, d r ∈ R
def K1 : Prop := ∀ A : FrobeniusPsiRing, A.IsAdmissibleFrobeniusRing → ∀ d Φ N P b c B, IsFrobeniusCompatibleDerivation A d → IsHorizontalFrobenius A d Φ N → IsNormalTriangularForm A Φ P b c B → B ≠ 0 →
  ∃ η : A.Γˣ, IsKodairaSpencerForm A d N P B η ∧ A.ψ (A.y * η * c * ((b⁻¹ : A.Γˣ) : A.Γ)) = A.y * η
def K2 : Prop := ∀ A : FrobeniusPsiRing, A.IsAdmissibleFrobeniusRing → ∀ R t, IsLocalSubringWithParameter A R t → ∀ T : A.M, T.det ≠ 0 → ∃ (S S' : A.M) (G : A.Mˣ) (k : ℕ), HasEntriesInSubring₂ A R S ∧ HasEntriesInSubring₂ A R S' ∧
  S * S' = A.π ^ k • (1 : A.M) ∧ T = S * (G : A.M)
end PadicSections.G.OrderBoundAtPoint
