import GaussianModel.SteinbergRankThree.Automorphic.CompactImage.Karamata
import GaussianModel.SteinbergRankThree.Automorphic.CompactImage.PeterWeyl
import GaussianModel.SteinbergRankThree.Automorphic.Covers.EulerFactors
import GaussianModel.RankTwo.Automorphic.Covers.Conductor.Basic
import GaussianModel.RankTwo.Automorphic.Primes.ConvolutionPole

noncomputable section
namespace SteinbergRankThree.Analysis.Image
open Filter Topology Finset MeasureTheory Matrix Automorphic
open scoped ComplexOrder
variable {F G : Type} [Field F] [NumberField F] [Group G] [TopologicalSpace G] {d : ℕ}

variable (G) in
def allReps : G →* ∀ ρ : Σ d, G →ₜ* unitaryGroup (Fin d) ℂ, unitaryGroup (Fin ρ.1) ℂ := .mk' (fun g ρ => ρ.2 g) fun _ _ => funext fun _ => map_mul ..

variable (G) in
def Bohr : Type := (allReps G).range.topologicalClosure deriving Group, TopologicalSpace, IsTopologicalGroup, T2Space

instance : CompactSpace (Bohr G) :=
  have (n : ℕ) : CompactSpace (unitaryGroup (Fin n) ℂ) := isCompact_iff_compactSpace.1 <|
    (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset isClosed_unitary fun _ m i j => by simpa using entry_norm_bound_of_unitary m i j
  have := @Pi.compactSpace (Σ n, G →ₜ* unitaryGroup (Fin n) ℂ) _ _ fun ρ => this ρ.1
  isCompact_iff_compactSpace.1 (allReps G).range.isClosed_topologicalClosure.isCompact
instance : MeasurableSpace (Bohr G) := borel _
instance : BorelSpace (Bohr G) := ⟨rfl⟩

variable (G) in
abbrev haar : Measure (Bohr G) := .haarMeasure ⊤
instance : IsProbabilityMeasure (haar G) := ⟨Measure.haarMeasure_self⟩

def bohr : G →ₜ* Bohr G := ⟨(allReps G).codRestrict (allReps G).range.topologicalClosure fun g => subset_closure ⟨g, rfl⟩,
  Continuous.subtype_mk (continuous_pi fun ρ => ρ.2.continuous) _⟩

theorem exists_extend (ρ : G →ₜ* unitaryGroup (Fin d) ℂ) : ∃ σ : Bohr G →ₜ* unitaryGroup (Fin d) ℂ, ∀ g, σ (bohr g) = ρ g :=
  ⟨⟨.mk' (fun x => x.1 ⟨d, ρ⟩) fun _ _ => rfl, continuous_pi_iff.1 continuous_subtype_val (⟨d, ρ⟩ : Σ d, G →ₜ* unitaryGroup (Fin d) ℂ)⟩, fun _ => rfl⟩

variable [MeasurableSpace G] [OpensMeasurableSpace G] (W : Weil F G)

end SteinbergRankThree.Analysis.Image
