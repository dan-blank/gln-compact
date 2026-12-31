import GaussianModel.FormsAsCovers.NearClass.CrossingNumbers.Volume
import GaussianModel.FormsAsCovers.ShtukaGraph.PairFibres
import GaussianModel.FormsAsCovers.ShtukaGraph.Measure.Main
import GaussianModel.AllRanks.Limit.Main
import GaussianModel.AllRanks.ModeratePlaces.NumberFieldShtukas

noncomputable section
namespace FormsAsCovers.Near.Cross
open Filter Topology Grand Grand.Limit Grand.Limit.Build NumberField FormsAsCovers.Graph
open Chow (of)
variable {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {P : Type} [PairPlaces n P]

theorem leg_or_pole (v) (p : P) : leg v p = 0 ∨ pole p = 0 :=
  ((pair p).chain.zFin_nonneg v).eq_or_lt'.imp (mul_eq_zero_of_left · _) sharp_of_zFin

theorem cl_leg (v) : cl (leg v : P → ℝ) = (step v / fdeg n) • cl pole := by rw [← sub_eq_zero, ← cl_mul, ← cl_sub]; exact cl_unit (unit_leg v)

theorem isPoly_pole : IsPoly (pole : P → ℝ) := by
  classical
  obtain ⟨q⟩ := Divisors.nonempty P
  have pos := div_pos (step_pos' (pair q).chain.prime) (Nat.cast_pos.2 (fieldDegree_pos n))
  have u := (units P).smul_mem (-(step (pair q).chain.prime / fdeg n)⁻¹) (unit_leg (pair q).chain.prime)
  generalize step (pair q).chain.prime / fdeg n = a at pos u
  refine ⟨{0, -a⁻¹ • fun p => leg (pair q).chain.prime p - a * pole p}, by simp, by simpa using u, fun p => ?_⟩
  obtain e | e := leg_or_pole (pair q).chain.prime p
  · simp [e, pos.ne', (pair p).chain.z_nonneg]
  · simp [e, pos, leg_nonneg]

variable (P) in
abbrev fibreMeets : Meets (2 * (frank n - 1)) P := generic (by have := fieldRank_pos n; omega) isPoly_pole

variable (P) in
def horizontal : Filter P := @almost _ P (fibreMeets P)

instance : CountableInterFilter (horizontal P) := letI := fibreMeets P; inferInstanceAs (CountableInterFilter (almost P))

theorem horizontal_zero {D : P → ℝ} (a : IsDivisor D) (b : ∀ p, 0 ≤ D p) (e : cl (pole : P → ℝ) * cl D = 0) : ∀ᶠ p in horizontal P, D p = 0 :=
  (@almost_nonpos _ P (fibreMeets P) D fun H _ ε pos => ⟨D, a, b, fun _ => le_rfl,
    show deg (cl pole * (cl D * ∏ i, cl (H i))) ≤ ε by simp [← mul_assoc, e, pos.le]⟩).mono fun p l => l.antisymm (b p)

theorem horizontal_pole : ∀ᶠ p in horizontal P, pole p = 0 := by
  obtain ⟨q⟩ := Divisors.nonempty P
  have a := (convex_pole (P := P)).isDivisor
  have := cl_mul_cl (((IsDivisor.of_unit (unit_leg (pair q).chain.prime)).add (a.const_mul _)).congr fun _ => sub_add_cancel ..) a (leg_or_pole _)
  rw [cl_leg, smul_mul_assoc, smul_eq_zero_iff_right (div_pos (step_pos' _) (Nat.cast_pos.2 (fieldDegree_pos n))).ne'] at this
  exact horizontal_zero a (fun _ => Chain.z_nonneg _) this

variable (P) in
theorem isUnits_pair : Tests.Flat.IsUnits fun p : P => (pair p).chain := ⟨(PairPlaces.chains P).unit, (PairPlaces.chains P).bound⟩

theorem eventually_horizontal_zp_eq_zero (N) : ∀ᶠ p in horizontal P, (pair p).chain.zp N = 0 :=
  have a := ((isUnits_pair P).isConvex_zp₂ N).isDivisor
  horizontal_zero a (fun _ => Chain.fibreWeight_nonneg ..) (cl_mul_cl convex_pole.isDivisor a fun _ => mul_eq_zero.1 (Chain.z_mul_fibreWeight ..))

end FormsAsCovers.Near.Cross
