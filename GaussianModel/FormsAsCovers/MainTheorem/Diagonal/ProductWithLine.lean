import GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.FibreSquare

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal.True

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Set Line

set_option allowUnsafeReducibility true in
attribute [local reducible] Model.line

variable {P P₀ ι : Type} [Limit.Divisors P] [Limit.Divisors P₀] {d d₀ n : ℕ} {X : Model P d} {X₀ : Model P₀ d₀} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n]
  {𝓖 : Grand.Setting L n} [Fintype ι] {B : Fibred 𝓖 X ι} {Φ : B.Flows} {π : P → P₀} {f : X₀.Hom X (· ∘ π)}

theorem exists_through {F G K : Type} [OpField F] [OpField G] [OpField K] (φ : F →ₒ G) (ψ : K →ₒ G) (h : ∀ a, ψ a ∈ True.field (range φ)) : ∃ j : K →ₒ F, ∀ a, φ (j a) = ψ a := by
  choose k e using fun a => show ∃ b, φ b = ψ a from field_le (isSub_range φ.toRingHom) le_rfl (h a)
  exact ⟨⟨.mk' ⟨⟨k, φ.injective (by simp only [e, map_one])⟩, fun _ _ => φ.injective (by simp only [e, map_mul])⟩
    fun a b => φ.injective (by simp only [MonoidHom.coe_mk, OneHom.coe_mk, e, map_add]), fun γ a => φ.injective (show φ (k _) = φ (γ • k a) by simp only [e, map_smul]),
      fun a => (φ.rank_map (k a)).symm.trans (e a ▸ ψ.rank_map a)⟩, e⟩

theorem scales_line {φ} {ψ : X.line.F →ₒ X.line.F} {t : ℚ} (h : X.Scales X φ id t) (x : ∀ s, ψ (old X s) = old X (φ s)) (y : ∀ q, ψ (new X q) = new X (t • q)) :
    X.line.Scales X.line ψ id t := by
  refine ⟨h.pos, fun a => (h.const a).imp fun b e => by rw [← const_compatibility, ← const_compatibility, x, e], ⟨1, by simp⟩, fun k => ?_⟩
  obtain ⟨m, f, maps, val⟩ := h.maps k
  refine ⟨m, f.prodMap (t • .id ℚ), ⟨fun φ => (map_mul ψ ..).trans (congrArg₂ (· * ·) (y _) ((x _).trans (congrArg _ (maps.x φ.1)))),
    ((X.slow m).tendsto_emb_image_sections.comp maps.base).congr fun _ => (image_comm x).symm⟩, fun p φ => ?_⟩
  show X.val m p.1 (f φ.1) + (t * φ.2 : ℚ) * p.2 = t * (X.val k p.1 φ.1 + φ.2 * p.2)
  rw [val]; push_cast [id]; ring

end FormsAsCovers.Summit.Diagonal.True
