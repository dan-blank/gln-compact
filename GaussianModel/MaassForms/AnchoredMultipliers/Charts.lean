import GaussianModel.MaassForms.AnchoredMultipliers.Heights
import GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section
namespace Maass.Anchored
open GaussianFoundations GaussianFoundations.Galois Lin.Sub

variable {Ω Ω' : Lin} {ι κ : Type} [Finite ι] [Finite κ] {Φ : Ω.Sub (Unit ⊕ ι)} {Φ' : Ω.Sub (Unit ⊕ κ)} {X Y B : Ω.Sub Unit}

@[simp] theorem rel_meet {x y} : (meet Φ Φ').Rel x y ↔ Φ.Rel x (fun i => y (.inl i)) ∧ Φ'.Rel x fun k => y (.inr k) := by simp [meet]

@[simp] theorem map_meet (φ : Hom Ω Ω') : φ (meet Φ Φ') = meet (φ Φ) (φ Φ') := by simp [meet]

namespace IsChart

theorem iff : IsChart Φ ↔ (∀ x, ∃ y, Φ.Rel x y) ∧ ∀ x, Φ.Rel x 0 → x = 0 := by
  have : IsChart Φ ↔ Φ.relPreimage ⊤ = ⊤ ∧ Φ.relPreimage ⊥ = ⊥ := by
    rw [relPreimage_top, relPreimage_bot]; exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [this, eq_top_iff, eq_bot_iff, SetLike.le_def, SetLike.le_def]; simp

variable (c : IsChart Φ)
include c

theorem exists_rel (x) : ∃ y, Φ.Rel x y := (iff.1 c).1 x

theorem map (φ : Hom Ω Ω') : IsChart (φ Φ) := ⟨by rw [← φ.map_map, c.total]; simp, by rw [← φ.map_comap, c.injective]; simp⟩

theorem relComp {G : Ω.Sub (Unit ⊕ Unit)} (g : IsChart G) : IsChart (Φ.relComp G) := iff.2 ⟨fun x =>
  let ⟨y, r⟩ := g.exists_rel x; (c.exists_rel y).imp fun _ s => rel_relComp.2 ⟨y, r, s⟩, fun x r =>
  let ⟨y, r, s⟩ := rel_relComp.1 r; (iff.1 g).2 x ((iff.1 c).2 y s ▸ r)⟩

omit c in
theorem isPacking [Ranked Ω] {G : Ω.Sub (Unit ⊕ Unit)} (g : IsChart G) : IsPacking G := by
  have a := rk_map_fst_add G; have b := rk_map_snd_add G; have := rk_le_one (G.map .snd); have := rk_nonneg (G.comap .inr)
  rw [g.total] at a; rw [g.injective] at b; simp only [rk_top, Nat.card_unique, Nat.cast_one, rk_bot] at a b
  have f : G.relImage ⊥ = ⊥ := by rw [relImage_bot]; exact rk_eq_zero.1 (by linarith)
  refine ⟨⟨⊤, by rw [g.total]; ext; simp⟩, eq_of_le_of_rk_le le_top (by simp; linarith), ?_, ?_⟩ <;>
    refine le_bot_iff.1 (rel_le_iff.2 fun x y ⟨r, e⟩ => ?_)
  · obtain rfl : x = 0 := by simpa using mem_bot.1 (mem_comap.1 e)
    obtain rfl : y = 0 := mem_bot.1 (f ▸ mem_relImage.2 ⟨0, zero_mem _, r⟩); exact .zero
  · obtain rfl : y = 0 := by simpa using mem_bot.1 (mem_comap.1 e)
    obtain rfl := (iff.1 g).2 x r; exact .zero

end IsChart

namespace Gauge
variable [Tensor Ω] (h : Gauge Ω)

def height (Φ : Ω.Sub (Unit ⊕ ι)) (X : Ω.Sub Unit) : ℝ := h (Φ.relImage X) - h (Φ.relImage ⊥)

@[simp] theorem height_bot : h.height Φ ⊥ = 0 := sub_self _

variable (c : IsChart Φ) (d : h.Dom Φ)
include c d

end Gauge

namespace Geometry
variable [Tensor Ω] {V : Type} {kind : V → Bool} (𝔊 : Geometry Ω kind)

@[simp] theorem along_height {ζ} (s) : (𝔊.along ζ s).height Φ X = 𝔊.height Φ X ζ := rfl

@[simp] theorem plane_height [DecidableEq V] {v w s} (l) : (𝔊.plane v w s l).height Φ X = pairing (𝔊.height Φ X) v w s := (pairing_sub ..).symm

end Geometry
end Maass.Anchored
