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

theorem avg_le (h : ∀ x ∈ W, ‖F x‖ ≤ M) (s : ℕ) : ‖L.avg ρ F s‖ ≤ M :=
  nmul (npow (by simp) _) (norm_sum_le_of_le_ultrametric ((norm_nonneg _).trans (h _ (hρ.pt (n := 1) (ω := 1) (by simp)))) fun _ k => h _ (hρ.pt k))

theorem shnirelmanIntegral_congr (h : ∀ x ∈ W, F x = G x) : L.shnirelmanIntegral ρ F = L.shnirelmanIntegral ρ G := by
  unfold shnirelmanIntegral avg
  congr! 4 with s ω k
  exact h _ (hρ.pt k)

theorem tendsto (h : L.IsLaurentAnalyticOn τ S W F) : Tendsto (L.avg ρ F) atTop (𝓝 (L.shnirelmanIntegral ρ F)) := by
  refine CauchySeq.tendsto_limUnder ?_
  induction h with
  | term r α _ => exact (avg_term hρ.rad r α).cauchySeq
  | add _ _ a b => rw [avg_add]; exact a.add b
  | @lim F G _ h ih =>
    refine Metric.cauchySeq_iff'.2 fun δ hδ => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 (ih _ (half_pos hδ)) _ (half_pos hδ)
    have k (s) : ‖L.avg ρ F s - L.avg ρ (G (δ / 2)) s‖ ≤ δ / 2 := by
      simpa only [avg, Finset.sum_sub_distrib, mul_sub] using avg_le hρ (h _ (half_pos hδ)) s
    simp only [dist_eq_norm] at hN ⊢
    exact ⟨N, fun n hn => (norm_sub_le_trans_ultrametric₂ (norm_sub_le_trans_ultrametric₂ (k n) (hN n hn).le) (by rw [norm_sub_rev]; exact k N)).trans_lt (half_lt_self hδ)⟩

theorem tendsto_avg_principalPart (h : L.IsLaurentAnalyticOn τ S W F) (α : Idx p d) :
    Tendsto (L.avg ρ fun x => τ.tm (L.mono x α) * F x) atTop (𝓝 (L.pp τ.tm ρ F α)) :=
  tendsto hρ ((IsLaurentAnalyticOn.monomial α.1 (by simp)).mul hρ.dom h.univ)

theorem principalPart_congr {tm : T → R} (h : ∀ x ∈ W, F x = G x) : L.pp tm ρ F = L.pp tm ρ G :=
  funext fun _ => shnirelmanIntegral_congr hρ fun x hx => by rw [h x hx]

theorem principalPart_add (hF : L.IsLaurentAnalyticOn τ S W F) (hG : L.IsLaurentAnalyticOn τ S W G) (α : Idx p d) :
    L.pp τ.tm ρ (fun x => F x + G x) α = L.pp τ.tm ρ F α + L.pp τ.tm ρ G α := by
  refine Tendsto.limUnder_eq ?_
  simpa only [mul_add, avg_add] using (tendsto_avg_principalPart hρ hF α).add (tendsto_avg_principalPart hρ hG α)

theorem principalPart_sub (hF : L.IsLaurentAnalyticOn τ S W F) (hG : L.IsLaurentAnalyticOn τ S W G) (α : Idx p d) :
    L.pp τ.tm ρ (fun x => F x - G x) α = L.pp τ.tm ρ F α - L.pp τ.tm ρ G α := by
  rw [eq_sub_iff_add_eq, ← principalPart_add hρ (hF.sub hρ.dom hG) hG]; simp

theorem norm_principalPart_le₂ (hF : L.IsLaurentAnalyticOn τ S W F) (h : ∀ x ∈ W, ‖F x‖ ≤ M) (α : Idx p d) :
    ‖L.pp τ.tm ρ F α‖ ≤ ‖τ.tm (mon ρ α.1)‖ * M :=
  le_of_tendsto' (tendsto_avg_principalPart hρ hF α).norm (avg_le hρ fun x hx => norm_mul_le_of_le (norm_mono (hρ.sub hx) _).le (h x hx))

variable {g b} {m : (d → L.X) → T} (h : L.Adm ρ g b) (hm : L.IsMul m) (to' : Set.MapsTo (L.aff g b) W W)
include h hm to'

end ArtinSoluble.P.Phase.LT.IsSampleSet
