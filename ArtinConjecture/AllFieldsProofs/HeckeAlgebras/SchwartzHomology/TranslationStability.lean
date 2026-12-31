import ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.AnnihilationStatement
import ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.ShapiroFiniteGeneration
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.LinearAlgebra.Dual.Lemmas
set_option autoImplicit false
set_option maxHeartbeats 400000
open MeasureTheory
open scoped Pointwise TensorProduct Topology
noncomputable section
namespace ArtinAllFieldsLemmas.CongruenceUnimodularity
open ArtinAllFieldsProofs.P3_11

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {O : Type} [CommRing O] {V : Type} [AddCommGroup V] [Module O V] {W : Type} [AddCommGroup W] [Module ℂ W]

structure Dat (ι : O →+* ℂ) (J : Subgroup G) (σ : Representation O J V) (σℂ : Representation ℂ G W)
    (B : V →+ Module.Dual ℂ W) (μ : Measure G) : Prop where
  cpt : IsCompact (J : Set G)
  opn : IsOpen (J : Set G)
  semilin : ∀ (o : O) (v : V), B (o • v) = ι o • B v
  contra : ∀ (j : J) (v : V), B (σ j v) = (B v).comp (σℂ (j : G)⁻¹)
  basis : ∃ (κ : Type) (_ : Finite κ) (e : Module.Basis κ O V), LinearIndependent ℂ (fun i => B (e i)) ∧
    Submodule.span ℂ (Set.range fun i => B (e i)) = ⊤
  haar : μ.IsHaarMeasure
  shift : ∀ f : G → ℂ, Continuous f → HasCompactSupport f → ∀ g, ∫ x, f (x * g) ∂μ = ∫ x, f x ∂μ

variable {ι : O →+* ℂ} {J : Subgroup G} {σ : Representation O J V} {σℂ : Representation ℂ G W}
  {B : V →+ Module.Dual ℂ W} {μ : Measure G}

end ArtinAllFieldsLemmas.CongruenceUnimodularity
