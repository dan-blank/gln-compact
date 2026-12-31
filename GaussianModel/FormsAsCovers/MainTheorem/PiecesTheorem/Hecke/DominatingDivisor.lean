import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.DeepSheafVanishing
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.BoundedUnits
import GaussianModel.FormsAsCovers.MainTheorem.ExactTests.BaseMajorant
import GaussianModel.FormsAsCovers.SheafTests.GlobalAtlas.LatticeAtlas

noncomputable section
namespace FormsAsCovers.Summit.Hecke
open Filter Topology Fibres FormsAsCovers.Tests
open Grand (Chain Exponent HasField)
open Grand.Limit (Divisors IsConvex units majorant majorant_pos SizeLE)
open FormsAsCovers.Graph (IsChains)
open FormsAsCovers.Infinity.True (pull)
variable {P Q ι : Type} {n d : ℕ}

inductive Term (α : Type) | zero | of (a : α) | sub (s t : Term α) | sup (s t : Term α)
  deriving Countable

def Term.eval (f : ι → ℝ) : Term ι → ℝ
  | zero => 0
  | of a => f a
  | sub s t => s.eval f - t.eval f
  | sup s t => max (s.eval f) (t.eval f)

def lattice (f : P → ι → ℝ) : AddSubgroup (P → ℝ) := .ofSub (.range fun (t : Term ι) p => t.eval (f p)) ⟨_, .zero, rfl⟩ <| by
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩; exact ⟨s.sub t, rfl⟩

variable [Divisors P] {X : Summit.Model P d} {B : (convex P).Convex} {c : P → Chain n} {υ f Z A : P → ℝ} {L : List (P → ℝ)}

variable (X B c υ f L) in
structure Ready [NeZero d] (S : Set (Exponent n)) (v : Exponent n) : Prop where
  spare : Transport.IsSpare X
  lines : ∀ v ∈ υ :: L, v ∈ units P ∧ |v| ∈ Deg B
  fibre : f ∈ Deg B ∧ IsConvex f
  charts : ∀ φ ∈ S, ∃ k ψ, (X.val k · ψ) = fun p => (c p).val φ
  pencil : ∀ φ ∈ S, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ H in polars P, X.IsBig H.1 → IsPencil X H (slow (fun p => (c p).val φ - ε * (c p).val v) υ L) f

end FormsAsCovers.Summit.Hecke
