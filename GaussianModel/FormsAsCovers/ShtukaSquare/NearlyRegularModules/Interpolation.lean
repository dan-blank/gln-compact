import GaussianModel.FormsAsCovers.ShtukaSquare.NearlyRegularModules.WildCommutators
import GaussianModel.FormsAsCovers.HallTheorem.RankRings
import GaussianModel.AllRanks.Variety.StructureModule

universe u v

noncomputable section
namespace FormsAsCovers.Blur.Letters
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Hall Hall.Pad Set Filter Topology MulOpposite
open Submodule (span subset_span span_le)
open RamanujanBound (SemiLength len)
open scoped ENNReal Pointwise

variable {K F Ω J : Type} [OpField K] [OpField F] [Consts K F] [Fintype J] {U : Ultrafilter Ω} {φ : F →ₒ Power K U} {δ θ ε : ℝ}

theorem exists_knot [Serves K F] (hc : ∀ a, φ (emb K F a) = Power.diag U a) {r : F → Ω → K} (hr : ∀ f, Variety.Rep (r f) (φ f)) {s y : F} {q : Ω → K}
    (hq : Variety.Rep q (φ s)) {A B : Set F} (fA : A.Finite) (fB : B.Finite) {z c Λ : ℝ} {n : ℕ} (z0 : 0 ≤ z) (c0 : 0 ≤ c) (Λ0 : 0 < Λ) (hy : ‖y‖ < θ)
    (near : Rk (span Kᵐᵒᵖ ((s * ·) '' A)) (span Kᵐᵒᵖ B ⊔ ideal K y) ≤ .ofReal z) (few : Rk (span Kᵐᵒᵖ B) (ideal K y) ≤ .ofReal c)
    (many : c + z + n * θ < n * δ) (rich : 1 - δ + (z + n * θ) / Λ ≤ excess K Λ A ∅) :
    ∃ (d : Knot (emb K F).toRingHom δ s) (ω : d.κ → Ω), (∀ i, d.α i ∈ insert 0 A ∧ d.β i ∈ insert 0 B) ∧ (∀ k, d.s₀ k = q (ω k)) ∧
      ∀ k i, d.a k i = r (d.α i) (ω k) ∧ d.b k i = r (d.β i) (ω k) := by
  have := fA.fintype; have := fB.fintype
  have θ0 := (norm_nonneg y).trans hy.le
  let a : A ⊕ B → F := Sum.elim (↑) 0
  let b : A ⊕ B → F := Sum.elim 0 (↑)
  let V i := s * a i - b i
  have hV i : Variety.Rep (fun ω => q ω * r (a i) ω - r (b i) ω) (φ (V i)) := by simpa [V] using (hq.mul (hr _)).sub (hr _)
  obtain ⟨P, l, h⟩ := exists_greedy _ (fun x => (rep_comb (r := fun ω i => q ω * r (a i) ω - r (b i) ω) hc hV x).tendsto)
    (eventually_small (fun f => ⟨_, hr f⟩) hc hV hy) δ n
  set I := P.inf fun ω => (comb K fun i => q ω * r (a i) ω - r (b i) ω).ker with hI
  have mem {x} : x ∈ I ↔ ∀ ω : P, ∑ i, (q ω * r (a i) ω - r (b i) ω) * x i = 0 := by
    simp only [hI, Submodule.mem_finsetInf, Subtype.forall]; rfl
  have fg : I.FG := saturated_iff_fg.1 (Finset.inf_induction (p := Saturated) Rk.closed_top (fun _ h _ => h.inf)
    fun _ _ => Gauge.Closed.comap (saturated_iff_fg.2 Submodule.fg_bot) _)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul n.cast_nonneg] at l h
  replace h := h.resolve_right fun h => many.not_ge <| by
    have : Rk ⊤ ((ideal K y).comap (comb K V)) ≤ .ofReal c + .ofReal z := by
      rw [← Rk.range_left, range_comb]
      refine (Rk.mono_left (span_le.2 ?_)).trans ((Rk.sup_left ..).trans_le (add_le_add few near))
      rintro _ ⟨i | i, rfl⟩
      exacts [Submodule.mem_sup_right (subset_span ⟨i, i.2, by simp [V, a, b]⟩), Submodule.mem_sup_left (by simpa [V, a, b] using subset_span i.2)]
    have := h.trans ((Rk.triangle ..).trans (add_le_add this l))
    rwa [← ENNReal.ofReal_add c0 z0, ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  refine ⟨{ κ := P, α := a, β := b, s₀ := (q ·), a := fun ω i => r (a i) ω, b := fun ω i => r (b i) ω, small := ?_, large := ?_ }, (↑),
    by simp +contextual [a, b], fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  · obtain ⟨_, ⟨x, m, rfl⟩, le⟩ := exists_sample_of_fg (fg.map (comb K V))
    exact ⟨_, (φ.rank_map _).ge.trans (h x m), fun x e => le ⟨x, mem.2 e, rfl⟩⟩
  obtain ⟨_, ⟨x, m, rfl⟩, le⟩ := exists_sample_of_fg (fg.map (comb K a))
  have : Rk (span Kᵐᵒᵖ A) (((ideal K y).comap (comb K V)).map (comb K a)) ≤ .ofReal z := by
    rw [show (s * ·) = lmul K s from rfl, ← Submodule.map_span, Rk.map_left, ← Rk.self_inf] at near
    refine le_trans (Rk.anti_right ?_) near
    rintro f ⟨m, k⟩
    obtain ⟨f', m', w, hw, e⟩ := Submodule.mem_sup.1 k
    rw [← Subtype.range_coe (s := A), ← range_comb] at m
    rw [← Subtype.range_coe (s := B), ← range_comb] at m'
    obtain ⟨⟨x, rfl⟩, x', rfl⟩ := And.intro m m'
    refine ⟨Sum.elim x x', mem_of_eq_of_mem (s := (ideal K y : Set F)) ?_ hw, by simp [a]⟩
    rw [eq_sub_of_add_eq' e]; simp [V, a, b, mul_assoc, Finset.mul_sum, sub_eq_add_neg]
  have := excess_le (K := K) (S := A) (T := ∅) (y := comb K a x) (Λ := Λ) (r := (z + n * θ) / Λ) (by positivity) (by
    rw [mul_div_cancel₀ _ Λ0.ne', ENNReal.ofReal_add z0 (by positivity)]
    exact (Rk.anti_right (le.trans le_sup_right)).trans ((Rk.triangle ..).trans (add_le_add this ((Rk.map_le ..).trans l))))
  exact ⟨x, mem.1 m, show _ ≤ ‖comb K a x‖ by linarith⟩

variable [HasPoints K F]

omit [HasPoints K F]
variable {E : Type} [AddCommGroup E] [Module ℚ E] {X : Pads K E}

end FormsAsCovers.Blur.Letters
