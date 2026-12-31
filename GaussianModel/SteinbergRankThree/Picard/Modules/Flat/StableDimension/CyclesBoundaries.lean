import GaussianModel.SteinbergRankThree.Picard.Modules.Flat.StableDimension.TightSubspaces

namespace SteinbergRankThree.Hodge

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Filter Topology Family

noncomputable section

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {𝓕 : Family V} {α ι β : Type} [Fintype α] [Fintype ι] [Fintype β] {κ ω : ℕ → ℝ} {Y Y' : ℕ → Sys Ω}
  {f : Copy V} {R : ℕ → Set Site}

namespace Spot

variable {S : Set Site} {N : Ω.Sub ι} {P : Ω.Sub Unit}

omit [Tensor Ω] in
theorem pow_eq_pi : P.pow (ι × Unit) = .pi fun _ => P := by ext; simp [Unique.forall_iff]

end Spot

namespace Sheaf

variable (X : ι → Sheaf V) {X' : β → Sheaf V} (n : ℕ)

def sources : Ω.Sub (ι × Unit) := .pi fun i => (X i).source n
def kernels : Ω.Sub (ι × Unit) := .pi fun i => (X i).kernel n
def piTopSubspace : Ω.Sub (ι × Unit) := .pi fun i => (X i).top n
def piLowSubspace : Ω.Sub (ι × Unit) := .pi fun i => (X i).low n

theorem kernels_mul : kernels (fun i => (X i).mul f) n = kernels X n ⊔ (f.kernel n).pow _ := by rw [Spot.pow_eq_pi]; exact Lin.Sub.pi_sup ..
variable {X}

theorem on_sums (h : ∀ i n, (X i).sites n ⊆ R n) : On (R n) (sources X n) ∧ On (R n) (kernels X n) ∧ On (R n) (piTopSubspace X n) ∧ On (R n) (piLowSubspace X n) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine Class.pi _ fun i => On.mono ?_ (h i n)
  exacts [(X i).on_source n, (X i).on_kernel n, (X i).on_top n, Class.inf _ ((X i).on_source n) ((X i).on_bot n)]

end Sheaf

namespace Spot

open Sheaf

variable (s : Spot V α ι β) {K : ℕ → Ω.Sub (β × Unit)} (n : ℕ)

variable {s} (o : f.Off s.sites)

variable [Complete Ω]

theorem dimOf_mul {N : ℕ → Ω.Sub (ι × Unit)} (r : f.Off R) (l : ∀ n, s.sites n ⊆ R n) (h : ∀ n, On (R n) (N n)) :
    𝓕.dimOf (κ * f.rank) (fun n => N n ⊓ (f.source n).pow _) (kernels (s.mul f o).X) Y = 𝓕.dimOf κ N (kernels s.X) (f.sys * Y) := by
  rw [← Family.dimOf_mul r h fun n => On.mono (on_sums n s.sites_le).2.1 (l n)]; simp only [← kernels_mul]; rfl

variable (t : 𝓕.Tempered κ (sources s.X) (kernels s.X)) (t₁ : 𝓕.Tempered κ (sources s.X₁) (kernels s.X₁))
include t t₁

end Spot

end

end SteinbergRankThree.Hodge
