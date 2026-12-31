import GaussianModel.FormsAsCovers.Boundary.NearlyFlatSheaves.KernelFiltration
import GaussianModel.FormsAsCovers.Boundary.NearlyFlatSheaves.Convergence
import GaussianModel.FormsAsCovers.Boundary.FormalLimit.TelescopeCone
import GaussianModel.FormsAsCovers.Boundary.FormalLimit.LimitTransfer
import GaussianModel.FormsAsCovers.Bounds.BandSheaves.MeanRank

noncomputable section
namespace FormsAsCovers.Boundary.Flat
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods FormsAsCovers.Tests.Limit FormsAsCovers.Boundary.Tower Filter Topology
open RamanujanBound.Descent (cone ext_cone)
open Big (on)
open scoped NNReal ENNReal
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {y z a Y k : Form 𝒜} {g : G}

variable [NeZero r] [Module ℝ G] {P : Type} (K : Cox 𝔸 P) {n₀ : ℕ} (reg : RegularFrom 𝔸 n₀)

def Level (y : Form 𝒜) : Prop := y.g ∈ K.nef ∧ -y.g ∈ K.nef

omit [NeZero r] in
variable {K} in
theorem Level.mul (h : Level K y) (k : Level K z) : Level K (y * z) := ⟨add_mem h.1 k.1, by simpa using add_mem k.2 h.2⟩

omit [NeZero r] in
variable {K} in
theorem Level.pow (h : Level K y) (n : ℕ) : Level K (y ^ n) := ⟨by simpa using nsmul_mem h.1 n, by simpa using nsmul_mem h.2 n⟩

def Stable (𝔸 : Axes 𝒜 r) (v : Form 𝒜) : Prop := ∀ (R : Type) [Ring R] [BigLength R] (σ : Stability (𝔸.Mod R)), IsMild σ → Respects σ v ∅

variable (t : ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], 𝔸.Mod R → ℝ)

variable (y Y k) in
structure IsGood (N : ℝ) : Prop where
  add : AddsOn t Y
  nonneg : 0 ≤ N
  le {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {X : 𝔸.Mod R} : Nil Y X.obj → |t R X| ≤ N * ‖X‖
  converges : Converges t Y
  dvd : y ∣ Y ^ 2 * k

variable {K t}
include reg

end FormsAsCovers.Boundary.Flat
