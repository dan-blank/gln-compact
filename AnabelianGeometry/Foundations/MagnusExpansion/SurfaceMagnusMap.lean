import AnabelianGeometry.Foundations.MagnusExpansion.SurfaceRingMaps
import AnabelianGeometry.Foundations.MagnusExpansion.ContinuousMapUniqueness

namespace PadicSections
namespace MagnusFiltration

open SurfaceWeightFiltration SurfaceWordRingMaps

namespace SurfaceMagnusMaps

def Good (p g w : ℕ) {F : Type} [Group F] [TopologicalSpace F] (x : SL g → F) (n : ℕ)
    (φ : F →* (SurfaceWordRing p g w n)ˣ) : Prop :=
  IsOpen (φ.ker : Set F) ∧
    ∀ i, ((φ (x i) : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) = 1 + SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i)

def Q (p g w n : ℕ) : Subgroup (SurfaceWordRing p g w n)ˣ where
  carrier := {u | (u : SurfaceWordRing p g w n) - 1 ∈ J p g w n 1}
  one_mem' := by
    show ((1 : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1 ∈ J p g w n 1
    rw [Units.val_one, sub_self]; exact zero_mem _
  mul_mem' := by
    intro u v hu hv
    show ((u * v : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1 ∈ J p g w n 1
    have e : ((u * v : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1 =
        ((u : SurfaceWordRing p g w n) - 1) * v + ((v : SurfaceWordRing p g w n) - 1) := by
      rw [Units.val_mul, sub_mul, one_mul]; abel
    rw [e]
    exact add_mem (mul_right_mem hu _) hv
  inv_mem' := by
    intro u hu
    show ((u⁻¹ : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1 ∈ J p g w n 1
    have e : ((u⁻¹ : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1 =
        (-((u : SurfaceWordRing p g w n) - 1)) * ↑u⁻¹ := by
      rw [neg_mul, sub_mul, Units.mul_inv, one_mul, neg_sub]
    rw [e]
    exact mul_right_mem (neg_mem hu) _

theorem unique (p : ℕ) {g w : ℕ} {F : Type} [Group F] [TopologicalSpace F] (x : SL g → F)
    (hF : IsPresented p F x {surfaceWord g}) (n : ℕ) (φ φ' : F →* (SurfaceWordRing p g w n)ˣ)
    (h : Good p g w x n φ) (h' : Good p g w x n φ') : φ = φ' := by
  have := hF.prop.grp
  exact ExistUniq.eq x hF.dense φ φ' h.1 h'.1 fun i => Units.ext (by rw [h.2 i, h'.2 i])

noncomputable def down (p : ℕ) [Fact p.Prime] (g : ℕ) {w : ℕ} (hw : 1 ≤ w) {m n : ℕ}
    (hmn : m ≤ n) {F : Type} [Group F] (φ : F →* (SurfaceWordRing p g w n)ˣ) : F →* (SurfaceWordRing p g w m)ˣ :=
  (Units.map (proj p g hw hmn).toMonoidHom).comp φ

theorem down_val (p : ℕ) [Fact p.Prime] (g : ℕ) {w : ℕ} (hw : 1 ≤ w) {m n : ℕ}
    (hmn : m ≤ n) {F : Type} [Group F] (φ : F →* (SurfaceWordRing p g w n)ˣ) (f : F) :
    ((down p g hw hmn φ f : (SurfaceWordRing p g w m)ˣ) : SurfaceWordRing p g w m) =
      proj p g hw hmn ((φ f : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) := rfl

theorem down_good (p : ℕ) [Fact p.Prime] {g w : ℕ} (hw : 1 ≤ w) {m n : ℕ} (hmn : m ≤ n)
    {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (x : SL g → F)
    (φ : F →* (SurfaceWordRing p g w n)ˣ)
    (hφ : Good p g w x n φ) : Good p g w x m (down p g hw hmn φ) := by
  refine ⟨Subgroup.isOpen_mono (fun f hf => ?_) hφ.1, fun i => ?_⟩
  · rw [MonoidHom.mem_ker] at hf ⊢
    unfold down; rw [MonoidHom.comp_apply, hf, map_one]
  · rw [down_val, hφ.2 i, map_add, map_one, proj_mk]

end SurfaceMagnusMaps

end MagnusFiltration
end PadicSections
