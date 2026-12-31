import GaussianModel.MaassForms.RichFields.Cancellation
import GaussianModel.MaassForms.RichFields.Mixture
import GaussianModel.MaassForms.RichFields.SiteRelations
import GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.NaturalTests

namespace SteinbergRankThree.Descent.Matrices

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Finset

variable {K F : Lin} [Tensor K] [Tensor F] {κ : Type} [Finite κ] {α : Type*} [Fintype α] {P : Set Site} {a b δ η : ℝ} {X : F.Sub κ} {g : Perm Site}

namespace Stable

theorem mono (h : Stable P a δ X) (l : a ≤ b) (k : δ ≤ η) : Stable P b η X := fun B o => (h o).trans (by have := rk_nonneg B; gcongr)

theorem image (h : Stable P a δ X) (g : Perm Site) : Stable (g '' P) a δ (perm g X) := fun B o => by
  have := h (B := perm g⁻¹ B) (by rwa [← on_image_perm (g := g), perm_perm_inv, Set.image_compl_eq g.bijective])
  rwa [← (perm g).rk_eq, Hom.map_inf, Lax.map_pow, perm_perm_inv, Emb.rk_eq] at this

protected theorem perm (h : Stable P a δ X) (f : ∀ s ∈ P, g s = s) : Stable P a δ (perm g X) := Site.image_of_fix f ▸ h.image g

variable [Complete F] [IsRich F]

omit [IsRich F] in
protected theorem map [Complete K] [IsRich K] {X : K.Sub κ} (h : Stable P a δ X) (e : SitedFieldEmbedding K F) : Stable P a δ (e X) := fun B o => by
  cases isEmpty_or_nonempty κ
  · have u := (rk_nonneg _).trans (h (Class.top _)); have v := (rk_nonneg _).trans (h (Class.bot _))
    grw [rk_le_card (e X ⊓ _)]
    simp [rk_bot] at u v ⊢; nlinarith [rk_nonneg B, rk_le_one B]
  obtain ⟨T, t, x, k⟩ := Site.exists_large ((eventually_on X).and (eventually_on B))
  obtain ⟨Φ, p, φ⟩ : ∃ Φ : K.Sub (κ ⊕ Unit), IsPacking Φ ∧ On Tᶜ Φ := by
    obtain ⟨Φ, p, -⟩ := (rich_top (Ω := K)).packings κ
    obtain ⟨g, o⟩ := exists_on_compl t Φ
    exact ⟨_, p.perm g, o⟩
  obtain ⟨R, sub, -, φ⟩ := On.exists_countable φ
  have n : (0 : ℝ) < Nat.card κ := mod_cast Nat.card_pos
  have key := Hall.le_surplus (S := P ∪ R) (Z := B) (by sites) (a / Nat.card κ) (e (pack Φ X))
  rw [Hall.surplus, Hall.crowd_map, ← Hom.map_inf, e.rk_eq, e.rk_eq, Hom.map_pack] at key
  have c := Hall.crowd_off (S := P ∪ R) (c := a / Nat.card κ) (K := pack Φ X)
  generalize Hall.crowd _ _ (pack Φ X) = C at *
  have v {L : Lin} [Tensor L] {Φ} {X : L.Sub κ} {B} (p : IsPacking Φ) (φ : On R Φ) (x : On T X) (b : On Rᶜ B) :
      rk (pack Φ X ⊓ B) = rk (X ⊓ B.pow κ) / Nat.card κ := by rw [← p.rk_pack (by sites), p.packs.pack_inf_pow (by sites), pow_unit]
  rw [v p φ x (by sites), v (p.hom _) (e.on φ) (e.on x) (by sites)] at key
  field_simp at key
  linarith [h (B := C) (by sites)]

end Stable

end SteinbergRankThree.Descent.Matrices
