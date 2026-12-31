import GaussianModel.Foundations.Sites.Main

noncomputable section
namespace Maass.Falls
open GaussianFoundations Lin.Sub Finset

variable {L : Lin} {α U V : Type} [Finite U] [Finite V]

theorem app_mem {U V : Type} (f : Mat U V) {N : L.Sub Unit} {x : U → L.M} (h : ∀ u, (fun _ => x u) ∈ N) (v) : (fun _ => f.app x v) ∈ N := by
  have e : f.app x v = _ := f.app_natural ((Pi.evalAddMonoidHom _ ()).comp N.group.subtype) (fun u => ⟨_, h u⟩) v
  rw [e]; exact (f.app (M := N.group) (fun u => ⟨_, h u⟩) v).2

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

theorem copies {E : Type} [Fintype E] {P : Class L} {N : L.Sub Unit} {A : E → L.Sub Unit} {c s : ℝ}
    (h : ∀ K, P K → K ≤ N → c * rk K - ∑ e, exc K (A e) ≤ s) (V : Type) [Finite V] :
    ∀ Z : L.Sub V, P Z → Z ≤ N.pow V → c * rk Z - ∑ e, exc Z ((A e).pow V) ≤ Nat.card V * s := by
  let p (V : Type) := ∀ [Finite V] (Z : L.Sub V), P Z → Z ≤ N.pow V → c * rk Z - ∑ e, exc Z ((A e).pow V) ≤ Nat.card V * s
  have equiv {U V} (e : U ≃ V) (h : p U) : p V := fun Z z l => by
    have := Finite.of_equiv _ e.symm
    have w (A : L.Sub Unit) : (A.pow V).reindex e.symm = A.pow U := by ext; simp [e.symm.surjective.forall]
    have x (A : L.Sub Unit) : exc (Z.reindex e.symm) (A.pow U) = exc Z (A.pow V) := by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← w, rk_reindex, ← rk_reindex e.symm (Z ⊓ _)]; rfl
    simpa only [x, rk_reindex, Nat.card_congr e] using h (Z.reindex e.symm) (P.comap z) (w N ▸ comap_mono _ l)
  refine Finite.induction_empty_option (P := p) equiv (fun Z _ _ => ?_) (fun {V} _ ih => equiv (Equiv.optionEquivSumPUnit V).symm fun Z z l => ?_) V
  · simp [show Z = ⊥ from le_bot_iff.1 fun _ _ => Subsingleton.elim _ _, rk_bot, excess_eq_rank_sub_rank_inf₂]
  have a := ih (Z.map .fst) (P.map z) (map_le_iff.2 fun x m => by simpa using fun i => mem_pow.1 (l m) (.inl i))
  have b := h (Z.comap .inr) (P.comap z) fun x m => by simpa using mem_pow.1 (l m) (.inr ())
  have x (A : L.Sub Unit) : exc (Z.map .fst) (A.pow V) + exc (Z.comap .inr) A ≤ exc Z (A.pow _) := by
    have a : (Z ⊓ A.pow _).map .fst ≤ Z.map .fst ⊓ A.pow V :=
      le_inf (map_mono _ inf_le_left) (map_le_iff.2 fun x m => by simpa using fun i => mem_pow.1 m.2 (.inl i))
    have b : (Z ⊓ A.pow _).comap .inr ≤ Z.comap .inr ⊓ A := fun x m => ⟨m.1, by simpa using mem_pow.1 m.2 (.inr ())⟩
    simp only [excess_eq_rank_sub_rank_inf₂]; linarith [rk_mono a, rk_mono b, rk_fst_inr Z, rk_fst_inr (Z ⊓ A.pow _)]
  have := sum_le_sum (s := univ) fun e _ => x (A e)
  rw [sum_add_distrib] at this; rw [rk_fst_inr Z, Nat.card_sum, Nat.card_unique (α := Unit)]; push_cast; linarith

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
