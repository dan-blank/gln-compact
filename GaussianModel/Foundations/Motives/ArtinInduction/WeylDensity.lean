import GaussianModel.Foundations.CompactLieGroups.LieAlgebra
import GaussianModel.Foundations.Motives.ArtinInduction.FreudenthalIdentity
import GaussianModel.Foundations.Motives.ArtinInduction.GeometricProgressions

noncomputable section
namespace GaussianFoundations.Motives.Induction
open GaussianFoundations.Lie Set Filter Topology TopologicalSpace
open scoped InnerProductSpace
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (g : G) {x : G}

def cartan : Subgroup G := (Subgroup.zpowers g).topologicalClosure

variable [CompactSpace G] [T2Space G] [IsLie G]

theorem metrizable : MetrizableSpace G := Alg.isEmbedding_rep.metrizableSpace

def fixed : Submodule ℝ (Alg G) := (Ad g).toLinearMap.eqLocus .id

def Generic : Prop := ∀ X ∈ fixed g, Exp X ∈ cartan g

def across (x : G) : Alg G →L[ℝ] Alg G := Ad x * (1 - (fixed g).starProjection)

def density (x : G) : ℝ := (1 - across g x).det

@[fun_prop] theorem continuous_across : Continuous (across g) := continuous_Ad.mul continuous_const

@[fun_prop] theorem continuous_density : Continuous (density g) := ContinuousLinearMap.continuous_det.comp (by fun_prop)

end GaussianFoundations.Motives.Induction
