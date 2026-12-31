import ArtinConjecture.AllFields.PadicFamilies.RefinedPairs.ParameterSpace
import Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements

open PadicHodge Polynomial
open scoped TensorProduct Matrix Classical
noncomputable section
namespace ArtinAllFields.SL.Loc
variable {p N : ℕ} [Fact p.Prime]

namespace Base
variable (F : Base p)

def d : ℕ := F.H.index

def q : Qp p := (p : Qp p) ^ F.f

def extend {M : Type} [One M] (ρ : F.H → M) (g : Γ p) : M := if h : g ∈ F.H then ρ ⟨g, h⟩ else 1

def charRep (χ : F.H →ₜ* (Qp p)ˣ) : LRep p 1 := dgL fun _ => F.extend χ

def weight (χ : F.H →ₜ* (Qp p)ˣ) (γ : Γ p) : Qp p := Classical.epsilon fun k => PhiModuleTheory.T.IsSen (F.charRep χ) γ (X - C k)

structure IsCrysChar (χ : F.H →ₜ* (Qp p)ˣ) (w : Γ p → ℤ) (α : Qp p) : Prop where
  root : EichlerShimuraIwahori.HasFrobeniusMatrix F.H (F.charRep χ) F.f (Matrix.scalar _ α)
  weight : ∀ γ, F.weight χ γ = w γ

end Base

variable {F : Base p}

namespace Pt
variable (z : Pt F N)

def rep : LRep p N := F.extend z.ρ

def slope (i : Fin N) : ℝ := F.d / F.f * -Real.logb p ‖∏ l ≤ i, (z.u l).val‖

def IsAlg (h : Γ p → Fin N → ℤ) (α : Fin N → Qp p) : Prop := ∀ i, F.IsCrysChar (z.χ i) (h · i) (α i / z.u i)

end Pt

variable (p N) in
structure Gap where
  emb : Γ p
  pos : Fin N
  lt : pos.val + 1 < N
  size : ℕ
  size_pos : 0 < size

def Gap.next (t : Gap p N) : Fin N := ⟨t.pos + 1, t.lt⟩

variable (F) in
def withGaps (s : Set (Gap p N)) : Set (Pt F N) :=
  {z | ∀ t ∈ s, F.weight (z.χ t.next) t.emb - F.weight (z.χ t.pos) t.emb = t.size}

def allGaps (h : Γ p → Fin N → ℤ) : Set (Gap p N) := {t | h t.emb t.next - h t.emb t.pos = t.size}

structure System (F : Base p) (N : ℕ) where
  supp : Set (Gap p N) → Set (Pt F N)
  closed : ∀ s, Closed (supp s)
  stable : ∀ s, Stable (supp s)
  control : ∀ s s', s ⊆ s' → ∀ z ∈ withGaps F s', (∀ t ∈ s' \ s, z.slope t.pos < t.size) → (z ∈ supp s ↔ z ∈ supp s')
  swap : ∀ (z z' : Pt F N) h α (i j : Fin N), j.val = i + 1 → (∀ γ, StrictMono (h γ)) → z'.ρ = z.ρ → z.IsAlg h α →
    z'.IsAlg h (α ∘ Equiv.swap i j) → α i ≠ F.q * α j → α j ≠ F.q * α i → z ∈ supp (allGaps h) → z' ∈ supp (allGaps h)

variable (p) in
def large : Filter (Subgroup (Γ p)) := ⨅ (U : OpenSubgroup (Γ p)) (B : ℕ), Filter.principal
  {H | IsOpen (H : Set (Γ p)) ∧ H.Normal ∧ H ≤ U ∧ B * Nat.card {ζ : Qp p // IsOfFinOrder ζ ∧ ∀ g ∈ H, g ζ = ζ} ≤ H.index}

end ArtinAllFields.SL.Loc
