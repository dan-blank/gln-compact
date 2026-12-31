import ArtinConjecture.SolubleLayers.PadicPeriods.Boundary.OverconvergentSums
import ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.BanachRing

open Filter Topology

namespace ArtinSoluble.P.Boundary
variable {p : ℕ} [Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] (B : Boundary p C)

theorem padicInt_mem (x : ℤ_[p]) : algebraMap (PadicAlgCl p) C (algebraMap ℚ_[p] _ x) ∈ Set.range B.j :=
  Bdry.padicInt_mem' B x

theorem isIntegralElem_of_norm_le {x : PadicAlgCl p} (h : ‖x‖ ≤ 1) : B.j.IsIntegralElem (algebraMap _ C x) :=
  Bdry.isIntegral_of_le B h

theorem norm_O {s : Finset C} (hs : ∀ c ∈ s, B.j.IsIntegralElem c) {x : B.F} (hx : x ∈ B.O s) : ‖x‖ ≤ 1 :=
  Bdry.O_le_one hs x hx

theorem null_sum {m : ℕ} {α ι : Type} (s : Finset ι) (c : ι → B.F) (x : ι → α → B.F)
    (hc : ∀ i ∈ s, c i ∈ Subring.closure {y | B.Bounded m {y}}) (hx : ∀ i ∈ s, B.Null m (x i)) :
    B.Null m fun a => ∑ i ∈ s, c i * x i a :=
  Finset.sum_fn s (fun i a => c i * x i a) ▸
    Finset.sum_induction _ (B.Null m) (fun _ _ => Bdry.null_add) Bdry.null_zero fun i h => Bdry.null_mul (hc i h) (hx i h)

end ArtinSoluble.P.Boundary
