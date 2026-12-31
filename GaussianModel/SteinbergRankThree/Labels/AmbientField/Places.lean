import GaussianModel.RankTwo.Foundations.ValuedLimits.LiouvilleInequality
import GaussianModel.Foundations.Limit.OptimalRepresentatives

noncomputable section

namespace SteinbergRankThree.RankPreservingPlaces
open GaussianFoundations RankTwoForms Filter Topology MeasureTheory Set
open Maass.Reduction.ValuationRanks.Valuations (ord)

variable {𝒯 : Ultrafilter ℕ} {Ω J : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s t : Set (ℕ × Ω)} {δ ε θ : ℝ} {e : ℕ → ℕ}

variable (𝒯 μ) in
def Likely (δ : ℝ) (s : Set (ℕ × Ω)) : Prop := ∀ η > 0, ∀ᶠ n in 𝒯, μ.real {v | (n, v) ∉ s} < δ + η

theorem Likely.of_mem {T} (h : T ∈ 𝒯) : Likely 𝒯 μ 0 {i | i.1 ∈ T} := fun _ p => mem_of_superset h fun _ m => by simpa [m] using p

theorem Likely.univ : Likely 𝒯 μ 0 univ := .of_mem univ_mem

theorem Likely.inter (h : Likely 𝒯 μ δ s) (k : Likely 𝒯 μ ε t) : Likely 𝒯 μ (δ + ε) (s ∩ t) := fun η p => by
  filter_upwards [h _ (half_pos p), k _ (half_pos p)] with n a b
  simp only [mem_inter_iff, not_and_or, ofPred_or]; exact (measureReal_union_le ..).trans_lt (by linarith)

variable {c : ℕ → ℝ} {L L' : Lin} [World L] [World L'] [Sheaves L] [Places L] {Λ : ModelUltralimit 𝒯 (fun _ => L) c L'} {V : L.Div} {μ : Measure L.Place}

theorem likely_loss (h : PlaceLaw V μ) {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {Y X B} (t : Λ.To Y X) (b : Bdl B) (p : 0 < θ) (q : 0 < ε)
    (l : ht B / ddeg V / θ + dist X B ≤ ε * δ) : Likely 𝒯 μ δ {i | rk ((Y i.1).map f) - testAt V i.2 (θ * c i.1) f (Y i.1) < ε} := fun η z => by
  have := h.isProbability
  obtain ⟨Z, best⟩ := Λ.exists_best b
  filter_upwards [(((best.tendsto_ht.div_const _).div_const _).add (t.tendsto_dist best.lim)).eventually_lt_const
    (l.trans_lt (mul_lt_mul_of_pos_left (lt_add_of_pos_right δ z) q))] with n lt
  have a := h.integral_loss_le_add f (Y n) (best.bdl n) (mul_pos p (Λ.pos n))
  simp only [mem_ofPred_eq, not_lt]
  refine lt_of_mul_lt_mul_left (((mul_meas_ge_le_integral_of_nonneg (.of_forall (by simp)) (by fun_prop) ε).trans a).trans_lt ?_) q.le
  convert lt using 2; ring

theorem exists_tendsto_testAt {I : Type} {𝒰 : Ultrafilter I} {t : I → ℕ} (h : Tendsto t 𝒰 𝒯) (v : I → L.Place) : ∃ T : Tests L',
    ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {Y X} (θ), Λ.To Y X → Tendsto (fun i => testAt V (v i) (θ * c (t i)) f (Y (t i))) 𝒰 (𝓝 (T θ f X)) := by
  refine ⟨fun θ _ _ _ _ f X => limUnder 𝒰.1 fun i => testAt V (v i) (θ * c (t i)) f ((Λ.exists_to X).choose (t i)), fun {_ κ} _ _ f Y X θ k => ?_⟩
  refine (tendsto_nhds_limUnder ?_).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun _ => abs_testAt_sub_le ..) (((Λ.exists_to X).choose_spec.dist_zero k).comp h))
  exact ((isCompact_Icc (a := 0) (b := (Nat.card κ : ℝ))).ultrafilter_le_nhds (𝒰.map _) (by simp [preimage])).imp fun _ => And.right

end SteinbergRankThree.RankPreservingPlaces
