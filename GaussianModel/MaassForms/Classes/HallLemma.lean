import GaussianModel.Foundations.Sites.Main

noncomputable section
namespace Maass.Falls
open GaussianFoundations Lin.Sub Finset

variable {L : Lin} {α U V : Type} [Finite U] [Finite V]

structure Conditions (α : Type) where
  (U E : Type)
  [finiteU : Fintype U]
  [finiteE : Fintype E]
  colour : E → α
  row : Mat U E

attribute [instance] Conditions.finiteU Conditions.finiteE

namespace Conditions
variable (F G : Conditions α) (N : L.Sub Unit) (A : α → L.Sub Unit)

def solutions : L.Sub F.U := N.pow F.U ⊓ (Lin.Sub.pi fun e => A (F.colour e)).comap ((Mat.pull Prod.fst).comp F.row)

def Weighs (μ : (α → ℝ) → ℝ) : Prop := ∀ f, ∑ e, f (F.colour e) = Fintype.card F.U * μ f

end Conditions

variable [Ranked L]

theorem rk_fst_inr (Z : L.Sub (U ⊕ V)) : rk Z = rk (Z.map .fst) + rk (Z.comap .inr) := by
  rw [← rk_exact .fst Z, add_comm, ← rk_map_eq (f := .inr (ι := U)) (X := Z.comap .inr) fun x _ h => by simpa [funext_iff] using h]
  congr 2; ext x
  refine ⟨fun ⟨m, z⟩ => ?_, by rintro ⟨y, m, rfl⟩; exact ⟨m, by simp [Pi.zero_def]⟩⟩
  have e : Mat.inr.app (x ∘ .inr) = x := by ext (i | i) <;> simp_all [funext_iff]
  exact ⟨_, mem_comap.2 (e.symm ▸ m), e⟩

namespace Conditions
variable {F : Conditions α} {μ : (α → ℝ) → ℝ} {δ s : ℝ} {N : L.Sub Unit} {A : α → L.Sub Unit}

def Bound (μ : (α → ℝ) → ℝ) (P : Class L) (N : L.Sub Unit) (A : α → L.Sub Unit) (s : ℝ) : Prop :=
  P N ∧ (∀ a, P (A a)) ∧ ∀ K, P K → K ≤ N → rk K - μ (fun a => exc K (A a)) ≤ s

structure Good (F : Conditions α) (μ : (α → ℝ) → ℝ) (δ : ℝ) : Prop where
  weighs : F.Weighs μ
  le {L : Lin} [Ranked L] {P : Class L} {N A s} : Bound μ P N A s → rk (F.solutions N A) ≤ Fintype.card F.U * (s + δ)

theorem Good.mono {η} (h : F.Good μ δ) (l : δ ≤ η) : F.Good μ η := ⟨h.1, fun b => (h.2 b).trans (by gcongr)⟩

end Conditions
end Maass.Falls
