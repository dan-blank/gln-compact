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

variable [Complete Ω] {F : SubField Ω} {R R₀ S S' : Set Site} {U U' Q Q' : Ω.Sub Unit} (r : F.Rich)
include r

end Maass.Congruence.Smoothing
