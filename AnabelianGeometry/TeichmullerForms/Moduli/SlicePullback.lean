import AnabelianGeometry.TeichmullerForms.Moduli.Generic
import AnabelianGeometry.TeichmullerForms.Moduli.Slices.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Series Slices

namespace Slice
variable {k : Type} [Field k] {g : ℕ} {G : Type} [Group G] [Fintype G] (S : Slice k g G)

variable [CharZero k] {R : Type} [CommRing R] [Algebra k R] (φ : S.A →ₐ[k] R) (hφ : φ.toRingHom.Etale) (t : R →ₐ[k] k)

theorem span_range_map_frame :
    .span R (Set.range fun i => Series.map (φ : S.A →+* R) (S.frame i)) = (S.fibre φ).quadratic := by
  let := ratAlgebra k S.A
  refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 (S.map_frame_mem_quadratic φ))) fun _ =>
    Covers.apply_mem ((S.chart.isStable_fibre_map S.restrict).quadratic_map _).2.2 .id _ fun q hq => ?_
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (S.span_frame.ge hq)
  exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => φ (c i), by simp⟩

variable [IsDomain R] (ht : t.comp φ = S.centre)

end Slice

end MainClauses.AnabelianReciprocity.Forms.Moduli
