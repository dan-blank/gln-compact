import GaussianModel.FormsAsCovers.HallTheorem.Angles.Subobjects.SumIntersectionRanks
import GaussianModel.Ramanujan.Stability.Straightening.OptimalSubobject

noncomputable section

namespace FormsAsCovers.Hall.Angles

open CategoryTheory Limits Real RamanujanBound RamanujanBound.Slicing Filter Topology

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {σ : Stability D} {θ b t ε w : ℝ} {X Y Q : D}

variable (σ b t X) in
structure Piece where
  {N Q : D}
  {f : N ⟶ X}
  {g : X ⟶ Q}
  tri : IsTri f g
  below : σ.below t N
  above : σ.above b Q

namespace Piece

theorem bounded (s : ℕ → Piece σ b t X) : σ.Bounded fun n => (s n).N :=
  have ⟨a, h⟩ := σ.exists_above X
  ⟨min a (b + π), _, fun n => ⟨(s n).tri.isExt.above₁ (h.mono (min_le_left ..)) (s n).above (min_le_right ..), (s n).below⟩⟩

variable (σ X) in
theorem exists_gauge (l : b ≤ t) (l' : t < b + π) : ∃ (ρ : Piece σ b t X → ℝ) (c c' : ℝ), (∀ p, c ≤ ρ p ∧ ρ p ≤ c') ∧
    ∀ (p p' : Piece σ b t X) u, u ≫ p'.f = p.f → ρ p ≤ ρ p' ∧ ConeLE σ.mass u (ρ p' - ρ p) := by
  have pos : 0 < cos ((t - b) / 2) := cos_pos_of_mem_Ioo ⟨by angles, by angles⟩
  let ρ (p : Piece σ b t X) := σ.proj ((b + t) / 2) p.N / cos ((t - b) / 2)
  have key (p p' : Piece σ b t X) (u) (e : u ≫ p'.f = p.f) : ρ p ≤ ρ p' ∧ ConeLE σ.mass u (ρ p' - ρ p) := by
    obtain ⟨C, v, s⟩ := IsTri.cone u
    obtain ⟨_, _, s', -⟩ := s.exists_octahedron p'.tri (e ▸ p.tri)
    have w : σ.Between b t C := ⟨s'.isExt.above₁ p.above p'.above, s.isExt.below₃ p.below p'.below⟩
    have : σ.mass C ≤ ρ p' - ρ p := by
      rw [← sub_div, le_div_iff₀ pos, σ.proj_additive _ s.isExt, add_sub_cancel_left]
      exact σ.mass_mul_cos_le w.mono (by angles)
    exact ⟨by linarith [σ.mass_nonneg C], C, v, s, this⟩
  let bot : Piece σ b t X := ⟨σ.isTri b X, (σ.below_lo ..).mono, σ.above_hi ..⟩
  let top : Piece σ b t X := ⟨σ.isTri t X, σ.below_lo .., (σ.above_hi ..).mono⟩
  exact ⟨ρ, ρ bot, ρ top, fun p => ⟨(key bot p _ (p.tri.lift (σ.loι b X) ((σ.below_lo b X).perp p.above le_rfl _)).choose_spec).1,
    (key p top _ (p.below.lift_ι p.f)).1⟩, key⟩

end Piece

end FormsAsCovers.Hall.Angles
