import GaussianModel.SteinbergForms.FilledFibre.Ultralimit.FrameLimits
import GaussianModel.SteinbergForms.FilledFibre.Forms.Matrices

noncomputable section
namespace SteinbergForms.Filling.Limit
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology
open SteinbergRankThree (Bop)

section
variable {L : Lin} {α β : Type} [Fintype α] [Fintype β] {σ τ : α → Type} {ρ : β → Type} [∀ a, Finite (σ a)] [∀ a, Finite (τ a)] [∀ b, Finite (ρ b)]

theorem sum_extend {ι : Type} [Finite ι] (f : ∀ a, L.Map ι (τ a)) (x a u) : (∑ a, (Lin.Map.ofMat (.extend fun u => (⟨a, u⟩ : Sigma τ))).comp (f a)) x ⟨a, u⟩ = f a x u := by
  rw [Lin.Map.sum_apply, Finset.sum_apply, Fintype.sum_eq_single a]
  exacts [by simp [Mat.extend, sigma_mk_injective.extend_apply], fun b n => by simp [Mat.extend, Function.extend_apply', n]]

def along (f : ∀ a, L.Map (σ a) (τ a)) : L.Map (Sigma σ) (Sigma τ) := ∑ a, (Lin.Map.ofMat (.extend (⟨a, ·⟩))).comp ((f a).comp (.ofMat (.pull (⟨a, ·⟩))))

@[simp] theorem along_apply (f : ∀ a, L.Map (σ a) (τ a)) (x) : along f x = fun p => f p.1 (x ⟨p.1, ·⟩) p.2 := funext fun ⟨_, _⟩ => (sum_extend ..).trans (by simp [Function.comp_def])

def turn : L.Map (Σ _ : α, β) (Σ _ : β, α) := .ofMat (.pull fun p => ⟨p.2, p.1⟩)

@[simp] theorem turn_apply (x) : (turn : L.Map (Σ _ : α, β) _) x = fun p => x ⟨p.2, p.1⟩ := by simp [turn, Function.comp_def]

variable [Tensor L] [ValuedField L]

end

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {I α β : Type} [Fintype α] [Fintype β] {𝒰 : Ultrafilter I} (V : ValuedPow 𝒰 1 K) [v : IsScaled V]

end SteinbergForms.Filling.Limit
