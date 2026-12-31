import GaussianModel.FormsAsCovers.ShtukaSquare.ZeroEstimate.GridInterpolation
import GaussianModel.QuaternionForms.Length.Matrix.Theorems

noncomputable section
namespace FormsAsCovers.Blur.Zero
open Finset Fintype QuaternionForms Filter Topology Matrix
open scoped BigOperators

variable {k E σ τ P : Type} [Field k] [VField E] [Algebra k E] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] [Fintype P]
  {D : σ → ℕ} {f : (σ → k) → E} {W U : σ → Finset k} {s r η : ℝ}

variable (k E) in
def integralScalars : Subring k := (integers E).comap (algebraMap k E)

variable (E) in
def Nodes (S : Finset k) : Prop := ∀ a ∈ S, a ∈ integralScalars k E ∧ ∀ b ∈ S, (a - b)⁻¹ ∈ integralScalars k E

theorem Nodes.mono {S T : Finset k} (h : Nodes E S) (l : T ⊆ S) : Nodes E T := fun a m => ⟨(h a (l m)).1, fun b n => (h a (l m)).2 b (l n)⟩

def defect (s : ℝ) (a : E) : ℝ := 1 - rks s a

variable (k E) in
class Roomy : Prop where
  out (n : ℕ) : ∃ S : Finset k, Nodes E S ∧ #S = n

variable [Roomy k E]

variable (k E) in
def nodes (n : ℕ) : Finset k := (Roomy.out (E := E) n).choose

@[simp] theorem card_nodes (n) : #(nodes k E n) = n := (Roomy.out n).choose_spec.2

end FormsAsCovers.Blur.Zero
