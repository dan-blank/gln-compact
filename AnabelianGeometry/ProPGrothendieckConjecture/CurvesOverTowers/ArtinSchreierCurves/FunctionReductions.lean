import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.ArtinSchreierCurves.DegreeFiltration
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.Graphs
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.FiniteKernel.Main
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.FiniteKernel.ReducedCurve

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers.N
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves Metric Polynomial
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {κ : ArtinSchreierExponent₂ p} {X : ClosedCurveField p} {A U : CurveWithCusps X} {v : SheetVertexData X} {N : ℕ} {χ : X.Au → ZMod N} {r : Qb p → PrimeFieldAlgClosure p} {a b : Qb p} {W : X.ValuationRings} {s : X.Au} {w : X.Ω} {x : ArtinSchreierPoint₂ κ}
structure VertexSubgroupDataOfExponent (κ : ArtinSchreierExponent₂ p) (A U : CurveWithCusps X) (v : SheetVertexData X) (χ : X.Au → ZMod N) (r : Qb p → PrimeFieldAlgClosure p) (H : Subgroup X.Au) : Prop where
  hp : p ≠ 2
  hm : A.IsHomExtendedByZero (pure 0) χ
  le : A.IsCoveringWithSameCusps U
  ke : ∀ s, s ∈ U.J ↔ s ∈ A.J ∧ χ s = 0
  vx : IsArtinSchreierVertexOfOrder A κ.ν v χ
  rd : IsResidueReductionMap p r
  eH : ∀ s, s ∈ H ↔ s ∈ A.J ∧ p • χ s = 0
def vR (v : SheetVertexData X) (r : Qb p → PrimeFieldAlgClosure p) (W : X.ValuationRings) (x : ArtinSchreierPoint₂ κ) : Prop := W ∈ v.P ∧ x.1 = (r (v.S W), r (X.ev W v.y))
variable {H : Subgroup X.Au} (h : VertexSubgroupDataOfExponent κ A U v χ r H)
include h
namespace VertexSubgroupDataOfExponent
def T : Subring (X.Ω × Rb κ) where
  carrier := {z | (∀ s ∈ U.J, s z.1 = z.1) ∧ ∀ W x, vR (κ := κ) v r W x → z.1 ∈ W ∧ ‖X.ev W z.1‖ ≤ 1 ∧ r (X.ev W z.1) = a0_ev x z.2}
  one_mem' := ⟨by simp, fun W x k => by simp [placeValue_one k.1.1.1, h.rd.1]⟩
  zero_mem' := ⟨by simp, fun W x k => by simpa [place_ev_zero k.1.1.1] using show r 0 = 0 from map_zero (unitBallReduction h.rd)⟩
  mul_mem' a c := ⟨fun s j => by simp [a.1 s j, c.1 s j], fun W x k => by
    obtain ⟨a1, a2, a3⟩ := a.2 W x k; obtain ⟨c1, c2, c3⟩ := c.2 W x k
    rw [Prod.fst_mul, place_ev_mul k.1.1.1 a1 c1, Prod.snd_mul, map_mul, ← a3, ← c3]; exact ⟨mul_mem a1 c1, (unitBallSubring₃ p).mul_mem a2 c2, (h.rd.2.1 _ _ a2 c2).2.1⟩⟩
  add_mem' a c := ⟨fun s j => by simp [a.1 s j, c.1 s j], fun W x k => by
    obtain ⟨a1, a2, a3⟩ := a.2 W x k; obtain ⟨c1, c2, c3⟩ := c.2 W x k
    rw [Prod.fst_add, place_ev_add k.1.1.1 a1 c1, Prod.snd_add, map_add, ← a3, ← c3]; exact ⟨add_mem a1 c1, (unitBallSubring₃ p).add_mem a2 c2, (h.rd.2.1 _ _ a2 c2).1⟩⟩
  neg_mem' a := ⟨fun s j => by simp [a.1 s j], fun W x k => by
    obtain ⟨a1, a2, a3⟩ := a.2 W x k
    rw [Prod.fst_neg, place_ev_neg k.1.1.1 a1, Prod.snd_neg, map_neg, ← a3]; exact ⟨neg_mem a1, (unitBallSubring₃ p).neg_mem a2, map_neg (unitBallReduction h.rd) ⟨_, a2⟩⟩⟩
end VertexSubgroupDataOfExponent
end ProPGrothendieck.CurvesOverTowers.N
