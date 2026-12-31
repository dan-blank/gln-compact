import GaussianModel.Foundations.Laurent.Residue.Basic
import GaussianModel.Foundations.Laurent.TwoVariables.Shear

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function Label Ser

variable {F F' : Type} [OpField F] [OpField F'] {G H : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G]
  [Group H] [TopologicalSpace H] [MeasurableSpace H] [CGroup H] {Y : Cover (Ser F) G} {Z : Cover (Ser F) H} {φ : F →ₒ F'}

namespace Cover

theorem map_between_shift (Y : Cover (Ser F) G) (φ : F →ₒ F') :
    (Y.between shift C).image (Ser.map (Ser.map φ)) = (Y.image (Ser.map φ)).between shift C := by
  rw [map_between deforms_shift deforms_C, between_image, shift_comp_map, map_comp_C]

def ReachesOrigin (Y : Cover (Ser F) G) : Prop := (Y.between shift C).Bounded ofShift

theorem Unramified.reachesOrigin (h : Y.Unramified) (m : Y.Meromorphic) : Y.ReachesOrigin := by
  obtain ⟨F', _, φ, h⟩ := h
  obtain ⟨u, h⟩ := iso_one_iff.1 h
  obtain ⟨n, p⟩ := m.exists_nat
  have q := h.poles (p.map φ)
  refine ⟨n + n, Link.in_of_apart fun a b ab B => (map_mem_dom_ofShift (φ := φ)).1 ?_⟩
  rw [← Label.image_apply, ← Link.image_apply, map_between_shift, h.between deforms_shift deforms_C, Link.ratio_apply ab]
  exact in_mul (ofShift.closed _) (fun A B => ofShift.mul_mem (shift_mem_dom_ofShift (q a A))
    (by rw [imageOn_apply, ← Label.image_inv]; exact C_mem_dom_ofShift ((q b).inv B))) B

theorem ReachesOrigin.isIso (h : Y.ReachesOrigin) (m : Y.Meromorphic) :
    (Y.image (Ser.map C)).IsIso (Y.image C) ((Y.between shift C).value ofShift) := by
  obtain ⟨n, p⟩ := m.exists_nat
  convert (Y.isIso_between deforms_shift deforms_C).value h <;> symm
  · exact Bounded.value_eq ⟨n, fun a b B => shift_mem_dom_ofShift (p a b B)⟩ (by simp [m.series])
  · exact Bounded.value_eq ⟨n, fun a b B => C_mem_dom_ofShift (p a b B)⟩ (by simp [m.series])

theorem Meromorphic.unramified_iff (m : Y.Meromorphic) : Y.Unramified ↔ Y.image (Ser.map C) ≋ Y.image C :=
  ⟨fun h => ((h.reachesOrigin m).isIso m).iso, fun i => ((unramified_C Y).of_iso i.symm).of_map⟩

namespace Unramified
variable (h : Y.Unramified) (m : Y.Meromorphic)
include h m

protected theorem map (φ : F →ₒ F') : (Y.image (Ser.map φ)).Unramified :=
  (m.map φ).unramified_iff.2 (by simpa using (m.unramified_iff.1 h).image (Ser.map (Ser.map φ)))

theorem prod (k : Z.Unramified) (n : Z.Meromorphic) : (Y.prod Z).Unramified :=
  (m.prod n).unramified_iff.2 (by simpa using (m.unramified_iff.1 h).prod (n.unramified_iff.1 k))

end Unramified

end Cover
end GaussianFoundations.Laurent
