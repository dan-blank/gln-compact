import GaussianModel.FormsAsCovers.SheavesAsTuples.ApproximateIsomorphisms

noncomputable section

namespace FormsAsCovers.Tuples
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology Function
open GaussianFoundations.Galois (SitedFieldEmbedding)
open Finset

variable {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] {M : Mod k} {j : SitedFieldEmbedding k L} {P Y Z : L.Sub Unit}
  {ι X : Type} [Fintype ι] [Fintype X] {η : ℝ}

structure Mod.Cuts (M : Mod k) (j : SitedFieldEmbedding k L) (P Y : L.Sub Unit) : Prop where
  definable : ∃ D, Definable (M.naturalOrOffSiteOperators j) D ∧ Y = P ⊓ D
  keeps : ∃ T : Set Site, T.Countable ∧ ∀ a ∈ M.ring, Lies (M.sites ∪ Tᶜ) a → Keeps (up j a) Y

theorem Mod.Cuts.bot : M.Cuts j P ⊥ := ⟨⟨⊥, .bot, by simp⟩, ∅, by simp⟩

structure Mod.Splits (M : Mod k) (j : SitedFieldEmbedding k L) (P Z : L.Sub Unit) (n : ℕ) (f : ℕ → Op L) : Prop where
  orth : OrthogonalIdempotents f
  zero {i} : n ≤ i → f i = 0
  off : On M.sitesᶜ Z
  range_eq : (∑ i ∈ range n, f i).range = P ⊓ Z
  cuts (l) : M.Cuts j P (∑ i ∈ range l, f i).range

variable [DecidableEq X] {n : ℕ} {f : X → ℕ → Op L} {Z : X → L.Sub Unit}

theorem exists_inner {κ : Type} [Countable κ] [Nonempty κ] (g : Laurent.Sym) (z : κ → Op L) : ∃ τ : (Op L)ˣ, ∀ i, g • z i = τ * z i * τ⁻¹ := by
  obtain ⟨e, s⟩ := exists_surjective_nat κ
  obtain ⟨_, ⟨τ, rfl⟩, -, h⟩ := OpField.swaps g ∅ (z ∘ e) Set.countable_empty (by simp)
  exact ⟨τ, s.forall.2 fun n => (Units.eq_mul_inv_iff_mul_eq _).2 (h n).symm⟩

end FormsAsCovers.Tuples
