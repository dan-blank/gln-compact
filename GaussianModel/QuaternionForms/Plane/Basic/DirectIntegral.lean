import GaussianModel.QuaternionForms.Plane.Basic.Functions

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Metric
open scoped ENNReal
variable {E E' : Type} [VField E] [VField E'] {γ α : Type*} [MulAction 𝔖 γ] {w : γ} {s s' t t' C C' : ℝ} {S : Set Site}
variable {T T' β β' : Type*} [MeasurableSpace T] [MeasurableSpace T'] {u : Label E T} {V : Set T} {ε : ℝ}

theorem rks_tensor_le {e a : E} (p : a ⫫ e) (h : C ≤ v e) (s : ℝ) : rks s (e * a) ≤ ‖e‖ * rks (s - C) a := by
  refine ge_of_tendsto (x := 𝓝[>] rks (s - C) a) ((tendsto_id.const_mul ‖e‖).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun r l => ?_)
  obtain ⟨b, ⟨k, l⟩, q⟩ := p.exists_fresh (exists_of_rks_lt l) fun g f b k => by rwa [v_smul, ← f, ← smul_sub, rank_smul]
  obtain ⟨x, x0, x1⟩ := EReal.lt_iff_exists_real_btwn.1 k
  norm_cast at x0
  grw [rks_le (b := e * b) (lt_of_lt_of_le (mod_cast by linarith) (le_v_mul h x1.le)), ← mul_sub, Apart.rank_mul (by apart), l]; rfl

@[simp] theorem conjLabel_apply (c : Eˣ) : conjLabel c u V = c * u V * ↑c⁻¹ := rfl
@[simp] theorem conjLabel_law (c : Eˣ) : (conjLabel c u).law = u.law := rfl

variable [MetricSpace T] {K : Set T}

theorem hasBasis_finePartitions : (finePartitions K).HasBasis (0 < ·) fun δ => {f | ∀ y ∈ K, f y ∈ K ∧ dist (f y) y < δ} :=
  hasBasis_biInf_principal' (fun a p b q => ⟨min a b, lt_min p q, fun _ h y m => (h y m).imp_right (by simp +contextual), fun _ h y m => (h y m).imp_right (by simp)⟩) ⟨1, one_pos⟩

theorem eventually_fine (p : 0 < ε) : ∀ᶠ f in finePartitions K, ∀ y ∈ K, f y ∈ K ∧ dist (f y) y < ε := hasBasis_finePartitions.mem_of_mem p

instance : (finePartitions K).IsCountablyGenerated :=
  (hasBasis_finePartitions.to_hasBasis' (p' := fun _ : ℕ => True) (s' := fun n => {f : SimpleFunc T T | ∀ y ∈ K, f y ∈ K ∧ dist (f y) y < 1 / (n + 1)})
    (fun _ p => (exists_nat_one_div_lt p).imp fun _ l => ⟨trivial, fun _ h y m => (h y m).imp_right (·.trans l)⟩)
    fun _ _ => eventually_fine (by positivity)).isCountablyGenerated

variable [SecondCountableTopology T] [BorelSpace T] [MetricSpace T'] [SecondCountableTopology T'] [BorelSpace T'] {a b : T → E} {c : E}

variable [VComplete E]

end QuaternionForms
