import GaussianModel.FormsAsCovers.Sheaf.Irregularity.Resolution
import GaussianModel.FormsAsCovers.Sheaf.Irregularity.CoordinateAction

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Sheaf

open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand Grand.GradedComplexes Blur.Letters ZeroObject Filter Topology
open scoped ModuleCat.Algebra

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜] {r : ℕ} (𝔸 : Axes 𝒜 r)
  {e b l : ℕ} {C η : ℝ}

section
variable {R : Type} [Ring R] [BigLength R] {M : GradedModule₂ 𝒜 R}

def NearlyRegular (b : ℕ) (M : GradedModule₂ 𝒜 R) (η : ℝ) : Prop :=
  ∀ a ∈ Finset.Icc (-(r + 2) : ℤ) b, defect 𝔸 M (a • 𝔸.h) ((a + 1) • 𝔸.h) ((a + 1 + 1) • 𝔸.h) ≤ .ofReal η

theorem Heights.cone {P P' φ} (h : Heights (R := R) (rayCoords (pad 𝔸)).cone.axes P' φ b l C) (mem : ∀ {M}, P M → P' ((coneF (pad 𝔸) R).obj M)) :
    Heights 𝔸 P (fun k M => φ k ((coneF (pad 𝔸) R).obj M)) b l (C * (b + 1 : ℕ)) :=
  h.pull _ (fun t => shortExact_window (ray_stable (pad 𝔸)) (t.map_of_exact ((rayHom (pad 𝔸)).res R))) mem
    (fun h => IsRegular.cone (𝔸 := pad 𝔸) (fun d => good_pad (h d)) rfl) fun h => IsNear.cone (𝔸 := pad 𝔸) ⟨h.1, h.2⟩

variable {G' B' σ' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike σ' B'] [AddSubgroupClass σ' B'] {𝒜' : G' → σ'} [GradedRing 𝒜'] in
def Tied (𝔸' : Axes 𝒜' r) (P : GradedModule₂ 𝒜' R → Prop) (irr : GradedModule₂ 𝒜 R → ℝ) (b l : ℕ) (C : ℝ) : Prop :=
  ∃ φ, Heights 𝔸' P φ b l C ∧ ∀ M N, SameRay 𝔸 𝔸' M N → irr M ≤ φ 0 N

end

end FormsAsCovers.Sheaf
