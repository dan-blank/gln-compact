import GaussianModel.Arakelov.Digits.ThickDiagonal
import GaussianModel.Arakelov.Digits.Regularity

attribute [local instance high] Pi.smul' Pi.module'
noncomputable section
namespace Arakelov.Digit
open Finset Filter Matrix RamanujanBound RamanujanBound.Variety
variable {k I σ R : Type} [CommRing k] [CommRing R] {d : ℕ} {X : Variety k}

theorem Tidy.entry {A J : Type} [CommRing A] {u : I → ℕ} {V W : I → Type} {f : ∀ i, (V i → A) → W i → R} (h : Tidy u f) (e : J → I) (v : ∀ j, V (e j) → A) (w : ∀ j, W (e j))
    (hv : Digits₁ (u <| e ·) v) : Digits (u <| e ·) fun j => f (e j) (v j) (w j) := (h e hv).seq _root_.id w

def each (U : Type) {V W : Type} (f : (V → R) →ₗ[R] W → R) : (U × V → R) →ₗ[R] U × W → R := .pi fun q => .proj q.2 ∘ₗ f ∘ₗ .funLeft R R (q.1, ·)

theorem Tidy.each {u : I → ℕ} (U : I → Type) {V W : I → Type} {f : ∀ i, (V i → R) →ₗ[R] W i → R} (h : Tidy u (f ·)) : Tidy u fun i => each (U i) (f i) :=
  fun _ e v hv => .of fun φ q => h.entry (e <| φ ·) (fun j p => v (φ j) ((q j).1, p)) (q · |>.2) (.of fun _ _ => hv.seq ..)

section
variable {V : Type} {h : X.G} {𝒜 : Atlas X h}

def sec (K : 𝒜.Sub V) (g : X.G) : Submodule k (V → X.A) := (.pi .univ fun _ => X.deg g) ⊓ ⨅ α, ((K α).restrictScalars k).comap ((𝒜.π α).toLinearMap.compLeft V)

attribute [irreducible] sec

theorem ker_iff [Base X d] [Fintype V] {W : Type} {g g'} {f : Matrix V W X.A} (m : Pure X g' f) {v : V → X.A} (deg : ∀ p, v p ∈ X.deg g) :
    (∀ α, 𝒜.π α ∘ v ∈ 𝒜.ker f α) ↔ v ᵥ* f = 0 := by
  simp only [Submodule.mem_comap, vecMulLinear_apply, ← Chart.vecMul, Submodule.mem_bot]
  exact ⟨fun z => funext fun w => 𝒜.eq_zero (m.vecMul deg w) fun α => congrFun (z α) w, fun z α => by simp [z]⟩

namespace Frame
variable (F : Frame X d) (g : X.G)

def form : (V × F.V g → k) →ₗ[k] V → X.A := .pi fun p => Fintype.linearCombination k (F.vec g) ∘ₗ .funLeft k k (p, ·)

variable {V : I → Type} {u : I → ℕ} {g : I → X.G} (s : ShortDeg u g)
include s

end Frame
end

namespace Setup
variable [e : Standard X] [base : Base X d] (S : Setup d X) {n : I → ℕ+} {V W : I → Type}

instance (u : I → ℕ) (g : X.G) : CardHasFewDigits u fun i => S.F.V (u i • g) := S.F.cardHasFewDigits_of_shortDeg (.smul .refl g)

variable (n) in
def ExactFamilyAt (K : ∀ i, S.𝒜.Sub (V i)) (a : X.G) (p : ℕ) : Prop := ∀ ⦃J : Type⦄ (φ : J → I),
  KoszulExactOn (fun i j => (S.x.val j ^ (n (φ i) : ℕ)) ^ p) fun q v => Digits₁ (n <| φ ·) v ∧ ∀ i, v i ∈ sec (K (φ i)) ((n (φ i) : ℕ) • (a + q • p • S.x.deg))

variable {S} [∀ i, Fintype (V i)] [CardHasFewDigits (n ·) V] {K : ∀ i, S.𝒜.Sub (V i)} {a : X.G} {p : ℕ}

variable (S) in
structure Positive {V : ℕ+ → Type} (E : ∀ n, S.𝒜.Sub (V n)) (a : X.G) : Prop where
  bundle : IsBundle (fun n => n) E
  exact (m p : ℕ) : S.ExactFamilyAt (fun n => n) E (a + m • S.x.deg) p

variable {V : ℕ+ → Type} [∀ n, Fintype (V n)] [CardHasFewDigits (fun n : ℕ+ => n) V] {E : ∀ n, S.𝒜.Sub (V n)} (h : S.Positive E a)
include h

end Setup
end Arakelov.Digit
