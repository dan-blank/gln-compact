import GaussianModel.FormsAsCovers.MainTheorem.Tempered.MatrixCoefficients.FirstBlock
import GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.Limits

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Coef

open Infinity Filter Topology Real
open Newton (invertibles)
open Capelli (Mat Weights leftFunDerivation envelope isOpen_det)
open Thom (Bdd)
open Matrix (of)
open Mean (stretch)
open Complex (I)

variable {k K : ℕ} {σ a : ℝ} {μ : Bool → Fin (k + 2) → ℂ} {h : Mat 2} {τ : ℂ} {D E : Module.End ℂ (Weights (k + 2))} {v : Weights (k + 2)} {c : Weights 2}

theorem stretch_eq : stretch (k := k) (2 * π * I) = scalar (.mk0 _ (Complex.exp_ne_zero (-(2 * π * I / (k + 2))))) := LinearMap.ext fun u => Weights.ext fun g _ => by
  rw [Mean.stretch_apply, scalar_apply]; congr 1; ext i j
  by_cases h : i = 0 <;> simp [Mean.first, h, mul_sub, Complex.exp_sub, Complex.exp_neg, div_eq_mul_inv]

variable (σ μ) in
def coefs : Filter (Weights (k + 2)) where
  sets := {S | ∃ N, ∀ u, (IsCoef σ μ N fun _ : Unit => u) → u ∈ S}
  univ_sets := ⟨0, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨N, h⟩ l => ⟨N, fun u c => l (h u c)⟩
  inter_sets := fun ⟨i, a⟩ ⟨j, b⟩ => ⟨i + j, fun u c => ⟨a u (c.mono (by simp)), b u (c.mono (by simp))⟩⟩

theorem exists_fits {S} (c : IsCompact S) (sub : S ⊆ invertibles 2) : ∃ M ≥ 1, ∀ h ∈ S, ∀ s : ℂ, 0 ≤ s.re → Fits M h 0 s := by
  have pos h (m : h ∈ S) : 0 < ‖h‖ := norm_pos_iff.2 (by rintro rfl; simpa [invertibles] using sub m)
  obtain ⟨⟨A, a⟩, B, b⟩ := And.intro (exists_subset_slab_of_isCompact c sub) (c.exists_bound_of_continuousOn (continuousOn_id.prodMk (continuous_norm.continuousOn.inv₀ (pos · · |>.ne'))))
  obtain ⟨M, one, x, y⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop A).and (eventually_ge_atTop B))).exists
  refine ⟨M, one, fun h m s p => ?_⟩
  have := (b h m).trans y
  simp [inv_le_iff_one_le_mul₀ (pos h m)] at this
  exact ⟨⟨sub m, (a m).2.1.trans x, (a m).2.2.trans x⟩, by simpa using this.1, by simpa using this.2, p⟩

theorem Tiny.eventually (t : Tiny σ μ K D) : ∀ᶠ u in coefs σ μ, ∀ h ∈ invertibles 2, ∃ C, ∀ s : ℂ, 0 ≤ s.re → ‖D u (pt h s)‖ ≤ C * exp ((4 * σ - 2 * k - K) * s.re) :=
  t.imp fun _ t _ c h m => let ⟨M, one, f⟩ := exists_fits isCompact_singleton (Set.singleton_subset_iff.2 m)
    (t c 1 (one_mem _) M one).imp fun _ l s p => by simpa using l.2 () _ _ _ (f h rfl s p)

def Leads (τ : ℂ) (a : ℝ) (v : Weights (k + 2)) (c : Weights 2) : Prop :=
  Bdd (invertibles 2) (fun j : ℕ => exp ((τ.re + a) * j)) fun j => ⇑((τ * j).exp • res j v - c)

namespace Leads
variable (l : Leads τ a v c)
include l

theorem left {B} (m : B ∈ envelope 2) (e : ∀ s u, B (res s u) = res s (E u)) : Leads τ a (E v) (B c) := by simpa only [map_sub, map_smul, e] using! bdd_envelope l m

theorem right (e i j) : Leads τ a ((rightF e (top i) (top j) - (if i = j then 2⁻¹ else 0 : ℂ) • tr e : Module.End ℂ (Weights (k + 2))) v) (rightF e i j c) := by
  have turn {w} {u : ℕ → Weights 2} (b : Bdd (invertibles 2) w (u ·)) : Bdd (invertibles 2) w fun i => Tempered.flip (u i) :=
    b.pull (Φ := fun (g : Mat 2) a b => g b a) isOpen_det (fun _ _ => by fun_prop) fun g m => (Matrix.det_transpose (of g)).trans_ne m
  have eq f : Tempered.flip (leftFunDerivation e i j (Tempered.flip f)) = _ := LinearMap.congr_fun (flipped_leftF (n := 2) e i j) f
  have := turn (bdd_envelope (turn l) (leftF_mem_envelope e i j))
  simp only [eq] at this
  simpa only [map_sub, map_smul, rightF_res] using! this

end Leads

variable {A : Type*} [CommRing A] [Algebra ℂ A] {ρ : A →ₐ[ℂ] Module.End ℂ (Weights (k + 2))} {t d : Bool → A} {z : A} {χ : A →ₐ[ℂ] ℂ}

end FormsAsCovers.Summit.Tempered.Coef
