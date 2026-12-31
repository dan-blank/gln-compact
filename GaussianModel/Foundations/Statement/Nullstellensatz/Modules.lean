import GaussianModel.Foundations.Nullstellensatz.Flat.Types

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open Galois Equiv Filter MeasureTheory

variable {V : ℕ → Type} {K M N Ω : Lin} [Sited K] [Sited N] [Sited Ω]

def away : Filter (Perm Site) := ⨅ S : {S : Set Site // S.Countable}, 𝓟 {g | Disjoint S.1 (g '' S.1)}

inductive OneCut (P : N.Sub Unit → Prop) : Multiset (Subquot N Unit) → Multiset (Subquot N Unit) → Prop
  | mk (S : Subquot N Unit) (c) {Z} (h : S.bot < Z) (k : Z < S.top) : P Z → OneCut P (S ::ₘ c) (⟨_, _, h⟩ ::ₘ ⟨_, _, k⟩ ::ₘ c)

@[simp] def Term.induce (B : Family V N) : ∀ {n}, Term V n → Lax N M → M.Sub (Fin n)
  | _, var a, φ => φ (B _ a)
  | _, top, _ => ⊤
  | _, inf e e', φ => e.induce B φ ⊓ e'.induce B φ
  | _, map f e, φ => (e.induce B φ).map f
  | _, comap f e, φ => (e.induce B φ).comap f
  | _, copy g e, φ => e.induce B (φ.comp (perm g).toLax)

namespace Family
variable (B : Family V N) (i : SitedFieldEmbedding K N)

def IsSubmodule {ι : Type} [Finite ι] (X : N.Sub ι) : Prop :=
  ∀ n a g, Indep (perm g (B n a)) X → rk ((perm g (B n a)).tens X) = rk (B n a) * rk X

protected structure IsModule : Prop where
  packings : (⊤ : SubField K).HasPackings
  constant (n : ℕ) (X : K.Sub (Fin n)) : ∃ a, B n a = i X
  le (n : ℕ) (a : V n) {ι : Type} [Finite ι] (X : N.Sub ι) : Indep (B n a) X → rk ((B n a).tens X) ≤ rk (B n a) * rk X
  eq (n a) : B.IsSubmodule (B n a)

def pieceType (S : Subquot N Unit) : TermValueList V := fun e => limUnder away fun g => rk (e.2.induce B (S.lax.comp (perm g).toLax))

def Refines : Multiset (Subquot N Unit) → Multiset (Subquot N Unit) → Prop := Relation.ReflTransGen (OneCut B.IsSubmodule)

def IsMeasure (S : Subquot N Unit) (μ : Measure (TermValueList V)) : Prop := IsFiniteMeasure μ ∧
  ∀ F : TermValueList V → ℝ, Continuous F → Measurable F → ∀ ε > 0, ∀ c, B.Refines {S} c → ∃ c', B.Refines c c' ∧
    ∀ c'', B.Refines c' c'' → |(c''.map fun T => T.size * F (B.pieceType T)).sum - ∫ τ, F τ ∂μ| ≤ ε

open Classical in
def measure (X Y : N.Sub Unit) : Measure (TermValueList V) := if h : X < Y then Classical.epsilon (B.IsMeasure ⟨X, Y, h⟩) else 0

def IsPart (W : Set (TermValueList V)) (X : N.Sub Unit) : Prop := B.IsSubmodule X ∧ B.measure ⊥ X = (B.measure ⊥ ⊤).restrict W

end Family

def ImitationsAreModules : Prop := ∀ (K L N : Lin) [Tensor K] [Tensor L] [Sited N] (i : SitedFieldEmbedding K N) (τ : SitedFieldEmbedding L N),
  (⊤ : SubField K).HasPackings → FlatExt i → ((Family.ofEmb i.toEmb).join (.ofEmb τ.toEmb)).IsModule i

end GaussianFoundations.Nullstellensatz
