import GaussianModel.MaassForms.TwoLegs.FixedLeg.GenericTranslates
import GaussianModel.MaassForms.Line.Interpolation.Existence

noncomputable section
namespace Maass.Legs.ReciprocityClassField.Fibres
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Rules

variable {L Ω : Lin} [World L] [Sheaves L] [Places L] [Tensor Ω] {Z : GaussianFoundations.Flow} {c : GaussianFoundations.Curve L Z} {D : Class L} {ι : Type} [Finite ι] {δ ε : ℝ}

abbrev Embedding (D : Class L) (Ω : Lin) [Tensor Ω] := GaussianFoundations.PPoint D D Ω

abbrev classes (Z : GaussianFoundations.Flow) : HaarGroup := { carrier := Z }

instance : LocallyFree (classes Z) (classes Z) := (fun G : HaarGroup => (inferInstance : LocallyFree G G)) (classes Z)

instance : (thin (classes Z)).NeBot := (fun G : HaarGroup => (inferInstance : (thin G).NeBot)) (classes Z)

theorem isProfile (α : Profile (classes Z)) : IsProfile (Z := Z) α := ⟨α.nonneg, α.integrable, α.hasCompactSupport⟩

variable (ξ : Embedding D Ω)

@[simps] def frame (F : Rules.Factor c.square) (k : ∀ φ, IsProfile φ → D (F.K φ)) : Maass.Frame Ω (classes Z) (classes Z) where
  K E := ξ (F.K E)
  width := F.width
  unit := F.width⁻¹
  sites := F.sites
  unit_pos := inv_pos.2 F.width_pos
  countable := F.countable
  on_K E := ξ.on (k _ (isProfile E)) (F.on_K _)
  rk_K E := by rw [ξ.rk_eq (k _ (isProfile E)), eq_inv_mul_iff_mul_eq₀ F.width_pos.ne', F.rk_K (isProfile E), Divisor.mass_eq_integral]; rfl
  K_sup E E' := by rw [← ξ.map_inf (k _ (isProfile E)) (k _ (isProfile E')), ← F.K_sup (isProfile E) (isProfile E')]; rfl

variable (c) in
def parts : Filter (Class L) := map (·.Dom) c.generic ⊔ 𝓟 {c.Alg}

instance : CountableInterFilter (parts c) := by unfold parts; infer_instance

end Maass.Legs.ReciprocityClassField.Fibres
