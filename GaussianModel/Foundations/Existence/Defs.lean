import GaussianModel.Foundations.Existence.VonNeumannAlgebra.Subspace
import GaussianModel.Foundations.Existence.WeakDerivatives
import GaussianModel.Foundations.Galois.Label.JointLabel

noncomputable section
namespace GaussianFoundations.Existence
open Filter Topology MeasureTheory Galois Equiv
open scoped ENNReal
variable {N N' G T : Type}

def IsPoly {V : Type*} [AddCommGroup V] [Module ℂ V] (D : ℕ) (f : ℂ → V) : Prop := ∃ a : ℕ → V, ∀ t, f t = ∑ i ∈ Finset.range (D + 1), t ^ i • a i

section
variable [TracialVonNeumannAlgebra N]

def IsFraction (D : ℕ) (f : ℂ → N) : Prop := ∃ (p : ℂ → N) (q : Polynomial ℂ), IsPoly D p ∧ q ≠ 0 ∧ ∀ t, f t = (q.eval t)⁻¹ • p t

end

variable [Hermitian N] [Hermitian N']

variable (N N') in
structure Embeds extends N →⋆ₐ[ℂ] N' where
  τ_map' (x) : τ (toFun x) = τ x
  map_move' (g x) : toFun (move g x) = move g (toFun x)

instance : CoeFun (Embeds N N') fun _ => N → N' := ⟨fun j => j.toStarAlgHom⟩

@[simp] theorem Embeds.τ_map (j : Embeds N N') (x) : τ (j x) = τ x := j.τ_map' x
@[simp] theorem Embeds.map_move (j : Embeds N N') (g x) : j (move g x) = move g (j x) := j.map_move' g x

variable [Constants N]

namespace FunctionField
variable (K : Line N)

def Spanned (D : ℕ) (A : K.Sub Unit) : Prop := ∃ F : Finset (ℂ → N), (∀ f ∈ F, IsPoly D f) ∧ ∀ᵍ t, K.val A t = F.sup fun f => im (f t)

def part (n : ℕ) (A : K.Sub Unit) : K.Sub Unit := Classical.epsilon (IsGreatest {B | B ≤ A ∧ K.Spanned n B})

def height (A : K.Sub Unit) : ℝ≥0∞ := ∑' n, .ofReal (rk A - rk (K.part n A))

end FunctionField

variable (K : Line N) (G) [Gleason G]

variable {K G} [Constants N']

end GaussianFoundations.Existence
