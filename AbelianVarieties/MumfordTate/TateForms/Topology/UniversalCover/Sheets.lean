import AbelianVarieties.MumfordTate.TateForms.Topology.UniversalCover.Defs

open Matrix Topology Filter Metric PowerSeries
open scoped Pointwise ContDiff

noncomputable section
namespace MumfordTateTateForms.V

variable {Z : Type} [TopologicalSpace Z] {x : Z}

theorem locPath_of_charts (h : ∀ p : Z, ∃ e : OpenPartialHomeomorph ℂ Z, p ∈ e.target) :
    LocallyPathConnectedSpace Z := by
  refine locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.2 fun p u hu pu => ?_
  obtain ⟨e, hp⟩ := h p
  have h1 : e.source ∩ e ⁻¹' u ∈ 𝓝 (e.symm p) :=
    (e.isOpen_inter_preimage hu).mem_nhds ⟨e.map_target hp, by simpa [e.right_inv hp] using pu⟩
  obtain ⟨r, hr, k⟩ := Metric.mem_nhds_iff.1 h1
  have pc : IsPathConnected (e '' ball (e.symm p) r) :=
    ((convex_ball _ r).isPathConnected ⟨_, mem_ball_self hr⟩).image'
      (e.continuousOn.mono fun z hz => (k hz).1)
  have nb : e '' ball (e.symm p) r ∈ 𝓝 p := by
    have := e.image_mem_nhds (e.map_target hp) (ball_mem_nhds _ hr)
    rwa [e.right_inv hp] at this
  refine mem_of_superset nb fun q hq => (pc.joinedIn _ (mem_of_mem_nhds nb) _ hq).mono ?_
  rintro _ ⟨z, hz, rfl⟩
  exact (k hz).2

end MumfordTateTateForms.V
