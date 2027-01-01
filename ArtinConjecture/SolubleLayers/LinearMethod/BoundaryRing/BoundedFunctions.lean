import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Taylor
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Kaplansky
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Chars
open Laurent
variable {p : ℕ} [hp : Fact p.Prime] {ι σ G C : Type} [CommGroup G] [TopologicalSpace G] [NormedField C]
  {f : Chars G C → C} {X Y : Set (Chars G C)}

def toFn : Chars G C →* C(G, C) :=
  ⟨⟨fun χ => ⟨fun g => χ g, Units.continuous_val.comp (map_continuous χ)⟩, rfl⟩, fun _ _ => rfl⟩

@[simp] theorem toFn_apply (χ : Chars G C) (g : G) : toFn χ g = χ g := rfl

variable [IsFiniteZpModule p G]
include hp

theorem hol_measure {V : Type} [NormedAddCommGroup V] [NormedSpace C V] (μ : C(G, C) →L[C] V) :
    Hol fun χ : Chars G C => μ (toFn χ) := by
  classical
  refine Hol.map μ fun U hU => UnifLim.approx (.of_approx 1 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := IsFiniteZpModule.exists_openSubgroup (hU.equi ε hε)
  have := Fintype.ofFinite (G ⧸ N.toSubgroup)
  let e (q : G ⧸ N.toSubgroup) : C(G, C) := .comp ⟨Pi.single q 1, continuous_of_discreteTopology⟩ ⟨QuotientGroup.mk, continuous_quot_mk⟩
  refine ⟨fun χ => ∑ q, (χ q.out : C) • e q, .sum _ fun q _ => ((Approx.apply _).smul hU (.const _)).unif, fun χ hχ => ?_⟩
  rw [one_mul, norm_sub_rev, ContinuousMap.norm_le _ hε.le]
  intro g
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N.toSubgroup g
  have he (q) : e q g = if (g : G ⧸ N.toSubgroup) = q then 1 else 0 := Pi.single_apply q (1 : C) g
  simpa [he, hn, ← mul_sub_one, norm_eq_one] using hN n.2 χ hχ

variable [IsUltrametricDist C]

variable [NormedAlgebra ℚ_[p] C] [IsAlgClosed C]

variable [CompleteSpace C]

end ArtinSoluble.L.Chars
