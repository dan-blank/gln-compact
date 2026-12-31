import GaussianModel.Arakelov.Digits.JetCount

noncomputable section
namespace Arakelov.Digit
open Finset Filter Matrix RamanujanBound RamanujanBound.Variety
open Fintype (card)
variable {k : Type} [CommRing k] {d l t : ℕ} {X : Variety k} {a b g : X.G}

namespace Frame
variable (F : Frame X d)

def double (g b) (f : (X.prod X).A) (p : F.V g) (q : F.V b) : k := F.cov b q (F.coords g f p)

def Link (t : ℕ) (y : F.V g → F.V b → k) : Prop := ∃ f, (f ∈ (X.prod X).deg (g, b) ∧ f ∈ diagonal X ^ t) ∧ F.double g b f = y

def Chain : ∀ {l : ℕ} {g b : X.G}, (Fin (l + 1) → ℕ) → (F.V g → (Fin l → F.V a) → F.V b → k) → Prop
  | 0, _, _, T, y => ∀ z, F.Link (T 0) (y · z ·)
  | _ + 1, _, _, T, y => (∀ q, Chain (Fin.tail T) fun u z p => y u (Fin.cons p z) q) ∧ ∀ u z, F.Link (T 0) fun p q => y u (Fin.cons p z) q

def Ker (T : Fin (l + 1) → ℕ) (g b : X.G) (f : (Fin l → F.V a) → (X.prod X).A) : Prop := (∀ z, f z ∈ (X.prod X).deg (g, b)) ∧ F.Chain T fun p z q => F.double g b (f z) p q

variable {F}

end Frame

namespace Setup
variable [e : Standard X] [base : Base X d] (S : Setup d X)

variable {S}

variable (S) in
structure Ample (t c : ℕ) : Prop where
  big : S.Big t (-(card S.σ • S.x.deg) + c • S.x.deg)
  top {g : X.G} : 0 ≤ e.degree (g - c • S.x.deg) → S.Positive (V := fun _ => Unit) (fun _ => ⊤) g
  omega : ∀ s ≤ t, ∀ {V : ℕ+ → Type} [∀ n, Fintype (V n)] [CardHasFewDigits (fun n : ℕ+ => n) V] {E : ∀ n, S.𝒜.Sub (V n)} {a : X.G}, S.Positive E a →
    0 ≤ e.degree a → S.Positive (fun n : ℕ+ => S.omega (s * n) ((n : ℕ) • (a + c • S.x.deg)) (E n)) (c • S.x.deg)

variable (S) in
abbrev leg (c : ℕ) := c • S.x.deg + c • S.x.deg

variable (S) in
def High (c : ℕ) (g : X.G) : Prop := 0 ≤ e.degree (g - S.leg c)

variable {c : ℕ} {T : Fin (l + 1) → ℕ}

theorem High.add (h : S.High c g) (p : 0 ≤ e.degree b) : S.High c (g + b) := by rw [High, add_sub_right_comm, map_add]; exact add_nonneg h p

end Setup
end Arakelov.Digit
