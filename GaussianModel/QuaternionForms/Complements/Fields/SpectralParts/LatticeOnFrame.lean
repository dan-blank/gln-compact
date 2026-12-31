import GaussianModel.Foundations.Ultralimits.SiteAction
import GaussianModel.QuaternionForms.Complements.Fields.SpectralParts.LatticeSummands

noncomputable section
namespace QuaternionForms.Text.Parts
open GaussianFoundations.Laurent Set Function Filter Topology
open scoped ENNReal Pointwise

variable {E : Type} [VField E] {X e : E} {s ε : ℝ} {g : 𝔖} {c a b d : ℕ → E} {n : ℕ} {f : Frame} {S : Set Site} {C : ℕ → Set Site}
  {α β : Type*} [MulAction 𝔖 α] [MulAction 𝔖 β] {z : α}

theorem exists_copy_lies [Nominal β] (l : Lies S z) (u : ¬S.Countable) (y : β) : ∃ g : 𝔖, g • z = z ∧ Lies S (g • y) := by
  classical
  obtain ⟨⟨A, a, c, l⟩, T, t, m⟩ := l.exists_countable, exists_lies y
  have j := Set.Infinite.natEmbedding (S \ A) fun h => u (h.countable.of_sdiff c)
  obtain ⟨k, i⟩ := Set.countable_iff_exists_injOn.1 t
  obtain ⟨g, e⟩ := GaussianFoundations.Site.exists_extend (c.union t) (f := fun s => if s ∈ A then s else j (k s)) fun x p y q h => by
    have := (j (k x)).2; have := (j (k y)).2
    dsimp only at h; split_ifs at h
    exacts [h, by grind, by grind, i (by grind) (by grind) (j.injective (Subtype.ext h))]
  refine ⟨g, l.fixed fun s h => by simp [e, h], (m.image g).mono (image_subset_iff.2 fun s h => ?_)⟩
  rw [mem_preimage, e s (.inr h)]; split
  exacts [a ‹_›, (j _).2.1]

end QuaternionForms.Text.Parts
