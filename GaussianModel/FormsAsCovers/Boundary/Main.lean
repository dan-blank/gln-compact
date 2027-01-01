import GaussianModel.FormsAsCovers.Boundary.Whittaker.AdelicMeasure
import GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.MassComparison
import GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.AdelicInvariance
import GaussianModel.FormsAsCovers.Boundary.UnitHalves.WeightTransfer
import GaussianModel.FormsAsCovers.Boundary.FormalSheaves.Germs
import GaussianModel.FormsAsCovers.Boundary.LowerBound.PrimeTwo
import GaussianModel.FormsAsCovers.ShtukaGraph.Chamber
import GaussianModel.FormsAsCovers.ShtukaGraph.FarCycleOverGraph
import GaussianModel.FormsAsCovers.Boundary.LowerBound.GapForms

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Boundary
open Filter Topology Grand Grand.Limit Grand.Cusp RamanujanBound.Cusp RamanujanBound.Change Boundary.Whittaker
open Bars (Whole Long)
open scoped Matrix
variable {P : Type} {n j : ℕ} [HasField n] [Divisors P] {S : Support P n} {E : Type*} [Values E] [Values.IsComplete E] {t : AdelicVector n} {c : P → Chain n} {τ : P → ℝ}

def width (i : ℕ) : ℝ := 1 / (i + 1)

theorem width_pos (i) : 0 < width i := Nat.one_div_pos_of_nat

variable (S t) in
structure LiesOn : Prop where
  units : HasUnits S.chain
  fixed (p) : (S.chain p).IsFixed
  cells : ∀ᶠ i in atTop, Bars.OnHorocycle S (width i) t

def Degree.lattices (I : Degree S E) (h : LiesOn S t) (e : j + 1 = frank n) (i : ℕ) : (GA (frank n) (Fld n) → ℝ) → E :=
  (I.measures (.second h.units h.fixed (width_pos i))).group e

open FormsAsCovers.Graph FormsAsCovers.Graph.GraphBandOrders
variable [NeZero n] [IsGauss (Fld n)] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Fld n))]

def thetaProfileOrder (p : Pair n) : ℝ := max (p.det.val (thetaUnit (base n) 0)) 0

theorem graph_le_thetaProfileOrder (p : Pair n) (σ) : graph p.det σ * profile (base n) σ ≤ thetaProfileOrder p := by
  by_cases z : graph p.det σ = 0
  · simp [z, thetaProfileOrder]
  simpa using le_max_of_le_left (c := 0) (le_hasSum (hasSum_thetaUnit p.det_fixed (isFinite_of_graph p.det_fixed z) 0) σ
    fun _ _ => mul_nonneg (graph_nonneg ..) (profile_pos (le_two (base n)) _).le) |>.trans_eq (c := thetaProfileOrder p) rfl

variable (P : Type) [PairPlaces n P]

variable (two : 2 ≤ frank n) (whole : ∀ᶠ p in almost P, Whole (pair p).chain) (nz : t ≠ 0)
include two whole nz

end FormsAsCovers.Boundary
