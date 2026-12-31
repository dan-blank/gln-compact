import ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.AnalyticFunctions

open Filter Topology
open scoped Matrix
set_option linter.unusedSectionVars false

namespace ArtinSoluble.P.Phase.LT
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {T : Type} [NormedField T] [CharP T p] [PerfectRing T p] [IsUltrametricDist T]
  {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [CharP κ p] {L : LT p T f κ} {d : Type} [Fintype d] [DecidableEq d]
  {R : Type} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R] {τ : Teich p T R}

def _root_.ArtinSoluble.P.Phase.Rad (ρ : d → T) : Prop := (∀ i, ρ i ≠ 0) ∧ ∀ i, ‖ρ i‖ < 1

variable (L) in
def torus (ρ : d → T) : Set (d → L.X) := {x | ∀ i, ‖x i‖ = ‖ρ i‖}

variable {S : Set d} {U : Set (d → L.X)} {F G : (d → L.X) → R} {ρ ρ' : d → T} {M : ℝ}

theorem _root_.ArtinSoluble.P.Phase.Rad.dom (h : Rad ρ) : L.Dom (L.torus ρ) :=
  fun i => ⟨_, _, norm_pos_iff.2 (h.1 i), h.2 i, fun _ hx => ⟨(hx i).ge, (hx i).le⟩⟩

theorem norm_root {n : ℕ} {ω : T} (h : ω ∈ Polynomial.nthRootsFinset n (1 : T)) : ‖ω‖ = 1 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 (by
    rw [← norm_pow, (Polynomial.mem_nthRootsFinset hn _).1 h, norm_one])

theorem IsLaurentAnalyticOn.ext (hU : L.Dom U) (hF : L.IsLaurentAnalyticOn τ S U F) (Λ : ((d → L.X) → R) → R) (M : ℝ)
    (h1 : ∀ F G, L.IsLaurentAnalyticOn τ S U F → L.IsLaurentAnalyticOn τ S U G → Λ (fun x => F x + G x) = Λ F + Λ G)
    (h2 : ∀ F δ, 0 < δ → L.IsLaurentAnalyticOn τ S U F → (∀ x ∈ U, ‖F x‖ ≤ δ) → ‖Λ F‖ ≤ M * δ)
    (h3 : ∀ r α, (∀ i ∉ S, 0 ≤ α i) → Λ (fun x => r * τ.tm (L.mono x α)) = 0) : Λ F = 0 := by
  induction hF with
  | term r α h => exact h3 r α h
  | add a b c e => rw [h1 _ _ a b, c, e, add_zero]
  | lim G a h ih =>
    refine norm_le_zero_iff.1 (ge_of_tendsto (x := 𝓝[>] (0 : ℝ))
      (((continuous_const_mul M).tendsto' 0 0 (mul_zero M)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun δ hδ => ?_))
    have A := (IsLaurentAnalyticOn.lim G a h).sub hU (a δ hδ)
    have := h1 _ _ A (a δ hδ)
    simp only [sub_add_cancel, ih δ hδ, add_zero] at this
    rw [this]; exact h2 _ δ hδ A (h δ hδ)

variable (hρ : Rad ρ)
include hρ

theorem pt_mem {n : ℕ} {ω : d → T} (h : ω ∈ Fintype.piFinset fun _ : d => Polynomial.nthRootsFinset n (1 : T)) :
    (∀ i, L.c (L.pt (ρ i * ω i)) = ρ i * ω i) ∧ (fun i => L.pt (ρ i * ω i)) ∈ L.torus ρ := by
  have e (i) : ‖ρ i * ω i‖ = ‖ρ i‖ := by simp [norm_root (Fintype.mem_piFinset.1 h i)]
  exact ⟨fun i => L.c_pt _ (e i ▸ hρ.2 i), fun i => (L.norm_pt (e i ▸ hρ.2 i)).trans (e i)⟩

variable [CompleteSpace R]

omit hρ in
theorem _root_.ArtinSoluble.P.Phase.null_iff {ι : Type} {l : Filter ι} {b : ι → ℝ} (h : ∀ i, 0 ≤ b i) :
    Tendsto b l (𝓝 0) ↔ ∀ δ > 0, ∀ᶠ i in l, b i ≤ δ := by
  simp [Metric.nhds_basis_closedBall.tendsto_right_iff, abs_of_nonneg (h _)]

end
end ArtinSoluble.P.Phase.LT
