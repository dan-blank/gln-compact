import GaussianModel.Foundations.Nullstellensatz.Spins.Basic
import GaussianModel.Foundations.Statement.Nullstellensatz.ClosedSystems

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Mean
open Galois Set Filter Topology Equiv Lin.Sub

variable {K L : Lin} [Tensor K] [Tensor L] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {S T B : Set Site} {X X' : L.Sub ι}

theorem on_of_le_perm (c : T.Countable) (h : ∀ g : Perm Site, (∀ s ∈ T, g s = s) → X ≤ perm g X) : On T X :=
  (on_iff c).2 fun g f => (h g f).antisymm' (by simpa using (perm g).mono (h g⁻¹ fun s m => g.symm_apply_eq.2 (f s m).symm))

theorem on_compl_perm {g : Perm Site} (o : On Bᶜ X) (f : ∀ s ∈ B, g s = s) : On Bᶜ (perm g X) := by
  have := On.image o g; rwa [g.image_compl, Site.image_of_fix f] at this

theorem exists_hull [Complete K] (j : SitedFieldEmbedding K L) (c : T.Countable) (o : On T X) (l : B ⊆ T) :
    ∃ H, On (T \ B) H ∧ X ≤ j H ∧ ∀ Z, On Bᶜ Z → X ≤ j Z → H ≤ Z := by
  obtain ⟨H, p, h⟩ : ∃ H, IsLeast {Z | On Bᶜ Z ∧ X ≤ j Z} H := ⟨Flag.glb fun Z : {Z // On Bᶜ Z ∧ X ≤ j Z} => Z.1,
    ((On.closed _ _).inter (isClosed_le continuous_const j.continuous)).mem_of_tendsto (Flag.tendsto_finset_inf_glb _) (.of_forall fun _ =>
      ⟨Class.finsetInf (On Bᶜ) fun Z _ => Z.2.1, by simp +contextual⟩), fun Z m => Flag.glb_le Subtype.val ⟨Z, m⟩⟩
  exact ⟨H, On.inter (on_of_le_perm c fun g f => h ⟨on_compl_perm p.1 fun s m => f s (l m), by simpa [On.fixed o f] using (perm g).mono p.2⟩) p.1,
    p.2, fun Z a b => h ⟨a, b⟩⟩

variable {J : Type} {α : J → Type} [∀ a, Finite (α a)] (P : Spins) {X X' X'' : ∀ a, L.Sub (α a)}

end GaussianFoundations.Nullstellensatz.Mean
