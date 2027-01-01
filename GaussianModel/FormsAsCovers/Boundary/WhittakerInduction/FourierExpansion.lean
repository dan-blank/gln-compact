import GaussianModel.FormsAsCovers.Boundary.WhittakerInduction.DistributionValuedMeasure
import GaussianModel.AllRanks.TestFunctions.Cutoff
import GaussianModel.AllRanks.TestFunctions.Poisson
import GaussianModel.AllRanks.TestFunctions.PartialIntegrals
import Mathlib.Data.Matrix.ColumnRowPartitioned

noncomputable section
namespace FormsAsCovers.Boundary
open Grand Grand.Test Grand.𝔸 Filter Topology Set MeasureTheory
open Matrix hiding vec map
variable {X ι : Type} [TopologicalSpace X] [Fintype ι] [DecidableEq ι] {S : Set X} {N : ℕ}

theorem graph_inverse (A : Matrix ι ι 𝔸) (x) : fromCols (1 : Matrix ι ι 𝔸) (0 : Matrix ι ι 𝔸) *ᵥ fromRows 1 A *ᵥ x = x := by
  rw [fromRows_mulVec, fromCols_mulVec_sumElim]; simp

def along (φ h : Test ι ℂ) (A : Matrix ι ι 𝔸) : Test ι ℂ :=
  Test.comp (fromRows 1 A).mulVecLin ⟨(fromCols 1 0).mulVecLin, graph_inverse A⟩ (φ.tensor h)

@[simp] theorem along_apply (φ h : Test ι ℂ) (A x) : along φ h A x = φ x * h (A *ᵥ x) := by simp [along]

variable {M : X → Matrix ι ι 𝔸}

abbrev rePart : Test ι ℂ →ₗ[ℝ] Test ι ℝ := Test.map Complex.reCLM

omit [DecidableEq ι] in
theorem seminorm_rePart (φ : Test ι ℂ) (k) : (rePart φ).seminorm k ≤ φ.seminorm k := by simpa using seminorm_map_le Complex.reCLM φ k

omit [DecidableEq ι] in
theorem IsFamily.re {Φ : X → Test ι ℂ} (h : IsFamily Φ) : IsFamily fun a => rePart (Φ a) where
  continuous y := Complex.continuous_re.comp (h.continuous y)
  steady c := (h.steady c).imp fun _ s => ⟨s.1, s.2.mono fun _ => (level_map_dvd ..).trans,
    fun k => (s.3 k).imp fun _ b => b.mono fun _ => (seminorm_rePart ..).trans⟩

variable [T2Space X] [LocallyCompactSpace X] [FirstCountableTopology X] {K : Pairing X ι}

variable (S K M) in
def form (φ h : Test ι ℂ) : ℝ := value S K fun a => rePart (along φ h (M a))

end FormsAsCovers.Boundary
