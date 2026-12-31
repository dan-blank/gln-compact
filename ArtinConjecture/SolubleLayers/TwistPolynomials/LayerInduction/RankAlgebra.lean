import ArtinConjecture.SolubleLayers.TwistPolynomials.LayerInduction.ZariskiClosure
import ArtinConjecture.SolubleLayers.TwistPolynomials.SkewPairs
noncomputable section
namespace ArtinSoluble.G.LayerInduction
open Matrix Charts Finset
variable {F P B ι κ : Type} [Field F] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] [Fintype κ] [DecidableEq κ]

structure Cover (c : P → P) (cB : B → B) (π : P → B) (m : ℕ) : Prop where
  inv : Function.Involutive c
  invB : Function.Involutive cB
  comm : ∀ a, π (c a) = cB (π a)
  lift : ∀ q, ∃ a, π a = q ∧ (cB q = q → c a = a)
  card : ∀ q, Nat.card {a // π a = q} = m

variable {c : P → P} {cB : B → B} {π : P → B} {m r : ℕ} {Lim : Set P → Pair P F → Prop} {G : Pair P F}

def Loose (c : P → P) (π : P → B) (X : Set P) : Prop := ∀ x ∈ X, ∀ y ∈ X, (π x = π y → x = y) ∧ (π (c x) = π y → c x = y)

theorem Cover.section (h : Cover c cB π m) {X : Set P} (hX : Loose c π X) :
    ∃ s : B → P, (∀ q, π (s q) = q) ∧ (∀ q, s (cB q) = c (s q)) ∧ ∀ x ∈ X, s (π x) = x := by
  obtain ⟨Z, le, hZ⟩ := Finite.exists_le_maximal (p := Loose c π) hX
  have h0 := hZ.1
  have i1 : ∀ a, c (c a) = a := h.inv
  have i2 : ∀ a, cB (cB a) = a := h.invB
  have i3 := h.comm
  have st : ∀ x ∈ Z, c x ∈ Z := fun x hx => hZ.mem_of_prop_insert (by
    rintro a (rfl | ha) b (rfl | hb)
    · have := h0 x hx x hx; grind
    · have := h0 x hx b hb; grind
    · have := h0 x hx a ha; grind
    · exact h0 a ha b hb)
  have : ∀ q, ∃ x ∈ Z, π x = q := fun q => by
    by_contra! H
    obtain ⟨x, h1, h2⟩ := h.lift q
    refine H x (hZ.mem_of_prop_insert ?_) h1
    rintro a (rfl | ha) b (rfl | hb)
    · grind
    · have := H _ (st b hb); have := H b hb; grind
    · have := H _ (st a ha); have := H a ha; grind
    · exact h0 a ha b hb
  choose s h1 h2 using this
  exact ⟨s, h2, fun q => (h0 _ (h1 _) _ (st _ (h1 q))).1 (by rw [i3, h2, h2]), fun x hx => (h0 _ (h1 _) _ (le hx)).1 (h2 _)⟩

def Translates (cB : B → B) (π : P → B) (Lim : Set P → Pair P F → Prop) (G : Pair P F) : Prop :=
  ∀ C : Matrix B B F, IsSkew cB C → Lim .univ fun e => G e + C.submatrix π π

variable [Infinite F] (S : IsLim c Lim) (o : Cover c cB π m) (h2 : (2 : F) ≠ 0) (hG : ∀ e, IsSkew c (G e)) (T : Translates cB π Lim G)
include S o h2 hG T

end ArtinSoluble.G.LayerInduction
