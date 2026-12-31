import GaussianModel.AllRanks.CountingFunctions.Sizes
import GaussianModel.AllRanks.Heights.SystemSize

noncomputable section
namespace Grand.Count.Sizes
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {φ : Scaling k} {H : Count.Sizes k} {h : Maass.Height k ⊤} {s δ T : ℝ}

section
variable {X : Sys Ω}

theorem tilt_le_of_size (x : ∀ h ∈ H, h.Size X s δ) (l : 0 ≤ T) : H.tilt X T ≤ #H * (s + T * δ) := by
  simpa only [tilt, nsmul_eq_mul] using sum_le_card_nsmul H _ _ fun h m => (x h m).tilt_le l

theorem size_of_tilt (x : X.Over k ⊤) (p : 0 < T) (le : H.tilt X T ≤ s) (m : h ∈ H) : h.Size X s (s / T) :=
  Maass.Height.size_of_tilt x p ((H.le_tilt m X p.le).trans le)

theorem Size.of_size (o : X.Over k ⊤) (x : ∀ h ∈ H, h.Size X s 0) : H.Size X (#H * s) := ⟨o, fun l => by simpa using tilt_le_of_size x l⟩

theorem Size.size (x : H.Size X s) (m : h ∈ H) : h.Size X s 0 := by
  refine ⟨x.over, ?_⟩
  rw [zero_mul, hasSize_zero]
  refine (Degrees.closed _).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
  obtain ⟨T, p, lt⟩ := ((eventually_gt_atTop 0).and
    ((((tendsto_const_nhds (x := s)).div_atTop tendsto_id).mul_const X.rank).eventually_lt_const (show 0 * X.rank < ε by simpa))).exists
  obtain ⟨B, b, t, d⟩ := (size_of_tilt x.over p (x.le p.le) m).out
  exact ⟨B, ⟨b, t⟩, by rw [dist_comm]; exact d.trans_lt lt⟩

variable (H) in
theorem eventually_tilt_le (x : X.Over k ⊤) (p : 0 < δ) : ∀ᶠ T in atTop, H.tilt X T ≤ δ * T := by
  obtain ⟨ε, e, lt⟩ := exists_pos_mul_lt p (2 * #H)
  choose s z using fun h : Maass.Height k ⊤ => h.exists_size x e
  filter_upwards [eventually_ge_atTop 0, (eventually_all_finset H).2 fun h _ => eventually_ge_atTop (s h / ε)] with T l big
  linear_combination tilt_le_of_size (fun h m => (z h).mono ((div_le_iff₀ e).1 (big h m)) le_rfl) l + T * lt.le

theorem eventually_tilt_flow (e : ∀ h ∈ H, φ.Scales h) (x : X.Over k ⊤) (p : 0 < δ) : ∀ᶠ t in 𝓝[>] 0, H.tilt (φ.flow t X) 1 ≤ δ := by
  filter_upwards [self_mem_nhdsWithin, tendsto_inv_nhdsGT_zero.eventually (H.eventually_tilt_le x p)] with t (z : 0 < t) l
  rwa [tilt_flow' e X z zero_le_one, ← le_div_iff₀' z, one_div]

end

variable {I : Type} {𝒰 : Ultrafilter I} {X : I → Sys Ω}

end Grand.Count.Sizes
