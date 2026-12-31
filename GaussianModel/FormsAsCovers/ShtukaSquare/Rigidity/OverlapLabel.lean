import GaussianModel.FormsAsCovers.ShtukaSquare.Rigidity.OperatorSize
import GaussianModel.QuaternionForms.ValuedField.Main

noncomputable section
namespace FormsAsCovers.Blur.Rigid
open GaussianFoundations.Laurent QuaternionForms Filter Topology
open scoped ENNReal

variable {R X K E 𝔾 I : Type} [Ring R] [OpField K] [VField E] {q : ℕ} {s : ℝ} {p : 𝒪 E}

theorem exists_sum_eq {D : 𝒪 E} (h : 1 ≤ q * rks s (D : E)) (deep : s ≤ v (p : E)) : ∃ a b : Fin q → 𝒪 E, ∑ i, a i * D * b i = p := by
  obtain ⟨w, S⟩ := exists_splits s (D : E)
  obtain ⟨u, c, -, r, e⟩ := 𝒪.exists_conj_const (e := .mk _ S.left) (𝒪.ext S.idem_left)
  obtain ⟨a, b, sum⟩ := exists_compression (x := c) (n := q) (by rwa [r, 𝒪.coe_mk, S.rank_left])
  have (b : 𝒪 E) : ∃ t, D * t = .mk _ S.left * b * p :=
    ⟨.mk (w * (b * p)) (le_v_mul_of_le (r := 0) S.inv (deep.trans (v_le_mul_left b.v_nonneg _)) (by simp)), 𝒪.ext (show (D : E) * (w * (b * p)) = D * w * b * p by simp [mul_assoc])⟩
  choose t eq using this
  refine ⟨fun i => 𝒪.ofConst E (a i) * ↑u⁻¹, fun i => t (u * 𝒪.ofConst E (b i)), ?_⟩
  simp only [mul_assoc _ D, eq, ← mul_assoc (𝒪.mk _ _), e]
  simpa [mul_assoc, Finset.sum_mul] using congrArg (𝒪.ofConst E · * p) sum

variable (R X) in
structure Glue where
  hom : (X → R) →+* R
  const (a : R) : hom (fun _ => a) = a

namespace Glue
instance : CoeFun (Glue R X) fun _ => (X → R) → R := ⟨(·.hom)⟩
attribute [simp] const
variable (Φ Ψ : Glue R X) (r : Size R)

theorem sub (f g : X → R) : Φ (fun h => f h - g h) = Φ f - Φ g := map_sub Φ.hom f g
theorem add (f g : X → R) : Φ (fun h => f h + g h) = Φ f + Φ g := map_add Φ.hom f g
theorem mul (f g : X → R) : Φ (fun h => f h * g h) = Φ f * Φ g := map_mul Φ.hom f g

def prod : Glue R (X × X) :=
  ⟨.mk' ⟨⟨fun f => Φ fun h => Ψ fun k => f (h, k), by simp⟩, by simp [mul]⟩ (by simp [add]), fun a => by change Φ (fun _ => Ψ fun _ => a) = a; simp⟩

theorem prod_apply (f) : Φ.prod Ψ f = Φ fun h => Ψ fun k => f (h, k) := rfl

def part (A : Set X) : R := Φ (A.indicator 1)

end Glue

variable [Group 𝔾] [TopologicalSpace 𝔾] [IsTopologicalGroup 𝔾] [MulSemiringAction 𝔾 K] {β : Set 𝔾}

end FormsAsCovers.Blur.Rigid
