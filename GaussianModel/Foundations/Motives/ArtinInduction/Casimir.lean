import GaussianModel.Foundations.Motives.ArtinInduction.WeylDensity

noncomputable section
namespace GaussianFoundations.Motives.Induction
open GaussianFoundations.Lie Set Filter MeasureTheory InnerProductSpace
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [IsLie G] {g x : G}

local notation "𝐞" => stdOrthonormalBasis ℝ (Alg G)

variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsFiniteMeasure ν]

omit [Group G] [IsTopologicalGroup G] [T2Space G] [IsLie G] in
theorem integrable {E : Type*} [NormedAddCommGroup E] {F : G → E} (c : Continuous F := by fun_prop) : Integrable F ν :=
  c.integrable_of_hasCompactSupport (.of_compactSpace _)

variable (g ν) in
def weigh : Measure G := ν.withDensity fun x => .ofReal (density g x)

instance : IsFiniteMeasure (weigh g ν) := isFiniteMeasure_withDensity_ofReal (integrable (continuous_density g)).2

end GaussianFoundations.Motives.Induction
