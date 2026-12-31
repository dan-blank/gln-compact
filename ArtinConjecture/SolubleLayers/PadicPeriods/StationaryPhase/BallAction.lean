import ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.OneVariable

open Filter Topology
open scoped Matrix
set_option linter.unusedSectionVars false

namespace ArtinSoluble.P.Phase.LT
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {T : Type} [NormedField T] [CharP T p] [PerfectRing T p] [IsUltrametricDist T]
  {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [CharP κ p] {L : LT p T f κ} {d : Type} [Fintype d] [DecidableEq d]
  {R : Type} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R] {τ : Teich p T R}
  [DecidableEq κ]
open LevelWeights

abbrev _root_.ArtinSoluble.P.Phase.Letter (d κ : Type) [Field κ] : Type := d × ℕ × κˣ

variable (L) in
structure Moves (β : d → WittVector p κ) (h : ℕ) where
  g : Letter d κ → Matrix d d (WittVector p κ)
  b : Letter d κ → d → WittVector p κ
  m : Letter d κ → (d → L.X) → T
  hg : ∀ l j j', (p : WittVector p κ) ^ (h + l.2.1) ∣ (g l - 1) j j'
  hb : ∀ l j, (p : WittVector p κ) ^ (h + (h + l.2.1)) ∣
    b l j - if j = l.1 then WittVector.teichmuller p l.2.2.1 * p ^ (h + l.2.1) else 0
  isMul : ∀ l, L.IsMul (m l)
  hm : ∀ l, ∃ (y : d → WittVector p κ) (z : WittVector p κ), ∀ x, m l x = L.E ((p ^ (h + l.2.1) * β l.1) •
    (WittVector.teichmuller p l.2.2.1 • x l.1 + (∑ j, (p * y j) • x j + (p ^ h * z) • L.ξ)))

theorem isUnit_iff (a : WittVector p κ) : IsUnit a ↔ WittVector.constantCoeff a ≠ 0 :=
  ⟨fun h => (h.map _).ne_zero, WittVector.isUnit_of_coeff_zero_ne_zero a⟩

variable {β : d → WittVector p κ} {h : ℕ} (M : L.Moves β h) {ρ : T} (hρ : ‖ρ‖ = (‖L.ξ‖ ^ (0.4 : ℝ)) ^ p ^ (f * h))
include hρ

variable (h7 : 7 ≤ p) {x : d → L.X} (hx : x ∈ L.torus fun _ => ρ)
include h7 hx

end
end ArtinSoluble.P.Phase.LT
