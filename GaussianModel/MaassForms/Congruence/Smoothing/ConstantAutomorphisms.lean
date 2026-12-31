import GaussianModel.MaassForms.AnchoredMultipliers.Smoothing.AuxiliarySubspace
import GaussianModel.MaassForms.RichFields.SiteRelations
import GaussianModel.Foundations.Laurent.OperatorCorrespondence.Basic
noncomputable section
namespace Maass.Congruence.Smoothing
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Function
open GaussianFoundations.Laurent (Op)

variable {Ω : Lin} [Tensor Ω] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {P : Class Ω} {θ τ : (Op Ω)ˣ} {X Y Z Z' : Ω.Sub ι} {δ δ' : ℝ}

def act (θ : (Op Ω)ˣ) : Emb Ω Ω := Op.turnEmb θ.isUnit

theorem mem_act {w} : w ∈ act θ X ↔ ∃ v ∈ X, (fun i => θ.1 (v i)) = w := Op.mem_turn_graph

theorem act_mul : act (θ * τ) X = act θ (act τ X) := by ext; simp [mem_act]

@[simp] theorem act_one : act 1 X = X := by ext; simp [mem_act]

@[simp] theorem act_act_inv : act θ (act θ⁻¹ X) = X := by simp [← act_mul]

theorem mul_mem (h : P θ.1.graph) (h' : P τ.1.graph) : P (θ * τ).1.graph := by rw [Units.val_mul, Op.graph_mul]; exact P.relComp h h'

theorem inv_mem (h : P θ.1.graph) : P θ⁻¹.1.graph := by
  have : θ⁻¹.1.graph = θ.1.graph.relSymm := rel_ext fun x y => by
    simp only [Op.rel_graph, rel_relSymm]; constructor <;> intro e <;> simp [← e, ← Op.mul_apply]
  exact this ▸ P.relSymm h

def Into (P : Class Ω) (δ : ℝ) (X Y : Ω.Sub ι) : Prop := ∃ θ : (Op Ω)ˣ, P θ.1.graph ∧ exc (act θ X) Y ≤ δ

namespace Into

theorem mono {P' : Class Ω} (h : Into P δ X Y) (l : δ ≤ δ') (p : P ≤ P' := by rfl) : Into P' δ' X Y := h.imp fun _ h => ⟨p h.1, h.2.trans l⟩

theorem trans : Into P δ X Y → Into P δ' Y Z → Into P (δ + δ') X Z := fun ⟨θ, m, h⟩ ⟨τ, n, k⟩ =>
  ⟨τ * θ, mul_mem n m, (excess_triangle₄ _ (act τ Y) _).trans (add_le_add (by simpa [act_mul]) k)⟩

theorem symm : Into P δ X Y → Into P (δ + rk Y - rk X) Y X := fun ⟨θ, m, h⟩ => ⟨θ⁻¹, inv_mem m, by
  rw [← (act θ).excess_hom_eq, act_act_inv, excess_swap₂, (act θ).rk_eq]; linarith⟩

end Into

variable [Complete Ω] {F : SubField Ω} {R R₀ S S' : Set Site} {U U' Q Q' : Ω.Sub Unit} (r : F.Rich)
include r

end Maass.Congruence.Smoothing
