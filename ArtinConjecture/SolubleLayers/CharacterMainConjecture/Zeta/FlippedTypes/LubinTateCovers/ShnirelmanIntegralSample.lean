import ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.Operators
open Filter Topology
namespace ArtinSoluble.P.Phase.LT
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {T : Type} [NormedField T] [CharP T p] [PerfectRing T p] [IsUltrametricDist T]
  {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [CharP κ p] {L : LT p T f κ} {d : Type} [Fintype d] [DecidableEq d]
  {R : Type} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R] {τ : Teich p T R}

structure IsSampleSet (ρ : d → T) (W : Set (d → L.X)) : Prop where
  rad : Rad ρ
  sub : W ⊆ L.torus ρ
  pt {n ω} : (ω ∈ Fintype.piFinset fun _ : d => Polynomial.nthRootsFinset n (1 : T)) → (fun i => L.pt (ρ i * ω i)) ∈ W

namespace IsSampleSet
variable {S : Set d} {W : Set (d → L.X)} {F G : (d → L.X) → R} {ρ : d → T} {M : ℝ} (hρ : IsSampleSet ρ W)
include hρ

theorem dom : L.Dom W := fun i => let ⟨a, b, h, k, l⟩ := hρ.rad.dom (L := L) i; ⟨a, b, h, k, fun x o => l x (hρ.sub o)⟩

variable {g b} {m : (d → L.X) → T} (h : L.Adm ρ g b) (hm : L.IsMul m) (to' : Set.MapsTo (L.aff g b) W W)
include h hm to'

end ArtinSoluble.P.Phase.LT.IsSampleSet
