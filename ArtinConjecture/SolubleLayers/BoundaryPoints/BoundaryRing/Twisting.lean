import ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.Content
import ArtinConjecture.SolubleLayers.PadicPeriods.BoundaryExistence

noncomputable section

namespace ArtinSoluble.D.BoundaryPointRing

open Filter Topology P P.Disc IsLocalRing

variable {p : ℕ} [Fact p.Prime] {C T σ : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] {B : Boundary p C}

variable (B) in
def takes {l : Filter ℕ} (hl : l ≤ atTop) : Subalgebra C (B.F × (ℕ → C)) where
  carrier := {z | B.Takes l z.1 z.2}
  mul_mem' a b := ⟨mul_mem a.1 b.1, by
    filter_upwards [a.2, b.2, hl (B.ι_mul a.1 b.1)] with n a b h using h.trans (congrArg₂ _ a b)⟩
  add_mem' a b := ⟨add_mem a.1 b.1, by
    filter_upwards [a.2, b.2, hl (B.ι_add a.1 b.1)] with n a b h using h.trans (congrArg₂ _ a b)⟩
  algebraMap_mem' c := ⟨B.dagger.algebraMap_mem c, .of_forall fun n => B.ι_algebraMap n c⟩

theorem mem_takes {l : Filter ℕ} (hl : l ≤ atTop) {z u} (h : B.Takes l z u) : (z, u) ∈ takes B hl := h

variable [Fintype σ] (ℓ : σ → ℚ_[p])

variable [CommRing T] [CA.IsCNL T] {O : Over T B}

theorem Over.Pt.norm_app (x : O.Pt) (u) : ‖x.app u‖ ≤ 1 :=
  (Over.IsCoeff.content (g := u.1) ⟨fun _ => u, by simp, fun _ => tendsto_const_nhds⟩).le_one x

variable (O) in
def Over.graph : Subring (MvPowerSeries σ T × MvPowerSeries σ O.tens) :=
  have := B.complete
  ⨅ (x : O.Pt) (χ : Chars p σ), (takes B le_rfl).toSubring.comap (((evHom x.app x.norm_app χ).comp (.snd _ _)).prod
    (RingHom.pi fun n => (evHom x.hom x.norm_le (B.θ ℓ n * χ)).comp (.fst _ _)))

end ArtinSoluble.D.BoundaryPointRing
