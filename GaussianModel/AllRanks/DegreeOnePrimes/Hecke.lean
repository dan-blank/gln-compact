import GaussianModel.AllRanks.DegreeOnePrimes.PrimeIdeals
import GaussianModel.Foundations.Hecke.Main

noncomputable section

namespace Grand.FPrime
open NumberField Filter Topology GaussianFoundations.Ideles MeasureTheory
variable {F : Type} [Field F] [NumberField F] {P : FPrime F → Prop}

theorem hecke (h : ∀ᶠ 𝔭 in cofinite, P 𝔭) {V : Set (GaussianFoundations.Ideles.Class F)} (m : V ∈ 𝓝 1) :
    ∀ᶠ z in comap pos atTop, ∃ 𝔭 : FPrime F, P 𝔭 ∧ primeClass 𝔭.place * z⁻¹ ∈ V := by
  obtain ⟨O, sub, o, one⟩ := mem_nhds_iff.1 (inter_mem m ((continuous_pos.tendsto' 1 0 pos_one).eventually_const_lt neg_one_lt_zero))
  obtain ⟨f, e, zero, k, m⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := 1)) o.isClosed_compl (by simpa)
  have i : 0 < ∫ u, f u := f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero k (fun u => (m u).1) (x := 1) (by simp [e rfl])
  have good : ∀ᶠ v : Place F in cofinite, (pnorm v).Prime → ∃ 𝔭, P 𝔭 ∧ 𝔭.place = v := by
    filter_upwards [eventually_place F, ((eventually_cofinite.1 h).image place).eventually_cofinite_notMem] with v a b p
    exact (a p).imp fun 𝔭 e => ⟨by_contra fun n => b ⟨𝔭, n, e⟩, e⟩
  filter_upwards [(GaussianFoundations.equidistribution F f f.continuous k).eventually_ne i.ne',
    ((eventually_cofinite.1 good).eventually_all.2 fun v _ => eventually_gt_atTop (Real.log (pnorm v) + 1)).comap pos] with z ne far
  obtain ⟨v, m⟩ : ∃ v : DegOne F, primeClass v.1 * z⁻¹ ∈ O := by contrapose! ne; simp [fun v => zero (ne v)]
  have l : -1 < pos (primeClass v.1 * z⁻¹) := (sub m).2
  rw [pos_mul, pos_primeClass, pos_inv] at l
  obtain ⟨𝔭, p, e⟩ := not_not.1 (mt (far v.1) (by linarith)) v.2
  exact ⟨𝔭, p, e ▸ (sub m).1⟩

end Grand.FPrime
