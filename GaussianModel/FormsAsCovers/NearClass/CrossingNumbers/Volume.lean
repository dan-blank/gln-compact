import GaussianModel.FormsAsCovers.ShtukaGraph.Weight
import GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.StandardLatticePatch
import GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.DeepTube

noncomputable section
namespace FormsAsCovers.Near.Cross
open Filter Topology Grand.Limit Tests Tests.Global
open FormsAsCovers.Graph hiding IsLabel
variable {P Λ : Type} [PseudoMetricSpace Λ] {d k : ℕ} [Meets d P]

theorem exists_cons {m : ℕ} (e : d = m + 1) (z : P → ℝ) (H : Fin m → P → ℝ) :
    ∃ K : Fin d → P → ℝ, (∀ Q : (P → ℝ) → Prop, Q z → (∀ i, Q (H i)) → ∀ i, Q (K i)) ∧ ∏ i, cl (K i) = cl z * ∏ i, cl (H i) := by
  subst e; exact ⟨Fin.cons z H, fun _ a b => Fin.cases a b, Fin.prod_univ_succ _⟩

abbrev generic {m : ℕ} (e : d = m + 1) {z : P → ℝ} (h : IsPoly z) : Meets m P :=
  { ‹Meets d P› with
    deg := deg ∘ₗ .mulLeft ℝ (cl z)
    graded u n := by simpa [Fin.prod_univ_succ] using Meets.graded (Fin.cons z u : _ → P → ℝ) (by omega)
    nonneg a b c := by simpa [mul_left_comm] using ((Made.prod c).cons h.convex).nonneg a b
    bound := by
      obtain ⟨C, l⟩ := Meets.bound P
      obtain ⟨M, pos, le⟩ := h.convex.isDivisor.le_weak
      refine ⟨M * C, fun D H a b c f => (inv_mul_le_iff₀ pos).1 ?_⟩
      obtain ⟨K, all, eq⟩ := exists_cons e (fun p => M⁻¹ * z p) H
      simpa [eq, cl_mul, mul_left_comm] using l D K a (all _ (Divisors.smul_mem (by positivity) h.convex) b) c
        (all (fun u => ∀ p, |u p| ≤ weak p) (fun p => by rw [abs_mul, abs_inv, abs_of_pos pos, inv_mul_le_iff₀ pos]; exact le p) f)
    small {D H} a b c f := by
      obtain ⟨K, all, eq⟩ := exists_cons e z H
      simpa [eq, mul_left_comm] using Meets.small a b c (all _ h f) }

variable {S C : Set P} {u v e : S → ℝ} {U V E : P → ℝ}

theorem under_majorant (a : IsDivisor U) : U ∈ under majorant := ⟨a, a.exists_le.imp fun _ => And.right⟩

theorem deg_congr (a : IsDivisor U) (b : IsDivisor V) (h : ∀ᶠ p in almost P, U p = V p) (x) : deg (cl U * x) = deg (cl V * x) :=
  congr($((global P).congr (under_majorant a) (under_majorant b) h) x)

def Extends (u : S → ℝ) (U : P → ℝ) : Prop := IsDivisor U ∧ ∀ᶠ p in almost P, (∀ m, U p = u ⟨p, m⟩) ∧ (p ∉ S → U p = 0)

def Inside (l : Filter P) (e : S → ℝ) : Prop := ∃ E : P → ℝ, IsDivisor E ∧ (∀ p : S, E p = e p) ∧ ∀ᶠ p in l, p ∉ S → E p = 0

theorem Inside.below {l} (h : Inside l e) (a : u ∈ (space S).Div) (b : Below u e) : Inside l u := by
  obtain ⟨⟨E, dE, eq, zero⟩, ⟨U, (dU : IsDivisor U), on⟩, c, c0, l⟩ := And.intro h (And.intro (Flat.mem_div_iff.1 a) b)
  exact ⟨fun p => max (min (U p) (c * E p)) (-(c * E p)), by fun_prop, fun p => by simp [eq, ← on, abs_le.1 (l p)],
    zero.mono fun p h m => by simp [h m]⟩

theorem Inside.exists : Inside (almost P) u → ∃ U, Extends u U | ⟨U, a, b, c⟩ => ⟨U, a, c.mono fun p h => ⟨fun m => b ⟨p, m⟩, h⟩⟩

def volume (u e : S → ℝ) : ℝ :=
  deg (cl (Classical.epsilon (Extends u)) * (-cl (Classical.epsilon fun E : P → ℝ => IsDivisor E ∧ ∀ p : S, e p = E p)) ^ d)

variable (π : Patch (space S) k Λ) {C : Set S}

structure IsTent (C : Set S) : Prop where
  inside : Inside (almost P) π.e
  concave (x) : ∃ V ∈ 𝓝 x, (space S).ConvexOn {p ∈ C | 0 < π.e p ∧ π.label p ∈ V} (-π.e)

end FormsAsCovers.Near.Cross
