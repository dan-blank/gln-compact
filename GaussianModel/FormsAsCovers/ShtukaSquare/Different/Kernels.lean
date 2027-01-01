import GaussianModel.FormsAsCovers.ShtukaSquare.Different.ApproximateSpanSample
import GaussianModel.FormsAsCovers.ShtukaSquare.Towers.SectionLimits

set_option maxHeartbeats 1000000

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal

theorem exists_choices {α β : Type} [Countable α] [Nonempty α] [Nonempty β] {P : ℝ → α → ℕ → β → Prop} (mono : ∀ ε δ a n x, ε ≤ δ → P ε a n x → P δ a n x)
    (h : ∀ ε > 0, ∀ S : Set α, S.Finite → ∀ᶠ n in late, ∃ x, ∀ a ∈ S, P ε a n x) : ∃ x : ℕ → β, ∀ ε > 0, ∀ a, ∀ᶠ n in late, P ε a n (x n) := by
  classical
  obtain ⟨f, onto⟩ := exists_surjective_nat α
  let Q (n k : ℕ) (x) := ∀ a ∈ f '' Iic k, P (1 / (k + 1)) a n x
  refine ⟨fun n => Classical.epsilon (Q n (Nat.findGreatest (∃ x, Q n · x) n)), fun ε p => onto.forall.2 fun j => ?_⟩
  obtain ⟨k, l, le⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const p).and (eventually_ge_atTop j)).exists
  filter_upwards [h _ (Nat.one_div_pos_of_nat (n := k)) _ ((finite_Iic k).image f), Nat.hyperfilter_le_atTop (eventually_ge_atTop k)] with n a (b : k ≤ n)
  have := Nat.le_findGreatest (P := (∃ x, Q n · x)) b a
  exact mono _ _ _ _ _ (le_trans (by gcongr) l) (Classical.epsilon_spec (Nat.findGreatest_spec (P := (∃ x, Q n · x)) b a) _ ⟨j, le.trans this, rfl⟩)

variable {K F ι σ : Type} [OpField K] [OpField F] [Consts K F] [Serves K F] [Fintype σ] [Nonempty σ] [Fintype ι] {r ε : ℝ} {d : ℕ} [NeZero d] {t e : σ → ℚ}

end FormsAsCovers.Blur.True
