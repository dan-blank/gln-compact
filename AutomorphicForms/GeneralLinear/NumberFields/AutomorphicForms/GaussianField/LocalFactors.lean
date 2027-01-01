import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.EulerProducts
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.RootPowerSums

open NumberField Filter Complex RamanujanSelberg MeasureTheory Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.NoTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top
open GeneralLinearForms.ProductsFromTransfers (tn)
open GeneralLinearForms.Descent (IR auxiliary_assembly_step_holds degs allFieldsUnramifiedCharacterRules_holds was waP unr fl)
open LocalInverseRoots LocalRootsTwistInduction
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]

theorem lr_ind {f : Form K} {S c} (h : Par f S c) (w : IsWeaklyAutomorphic (inductionToRat c)) : lr (inductionToRat c) = inductionToRat (lr c) := by
  have := s_Ra_adelesLocallyCompact K
  have := s_Ra_adelesLocallyCompact ℚ
  have ev : ∀ᶠ w in cofinite, Sat w f.φ (c w) := S.eventually_cofinite_notMem.mono h
  have ei : Eigen f := ev.mono fun w s => ⟨_, s⟩
  obtain ⟨Y, hs⟩ := has w
  have hY := hs.2
  choose o β ho p _ using fun w => form (v := w) ei
  obtain rfl : lr c = β := funext fun w => eq ⟨⟨1, fun _ => f, 0⟩, fun _ => o w,
    ⟨fun _ => rfl, ev.mono fun u s => (sat_iff fun _ => rfl).2 ⟨fun _ => c u, fun _ => s, by simp⟩⟩, fun _ => ho w, by simpa using p w⟩
  refine funext fun v => ?_
  choose o' ho' using fun i => s_WhittakerRays_St_o0 ℚ v _ (eigen hs i)
  refine eq ⟨Y, o', hs, ho', fun z => ?_⟩
  obtain ⟨T, hT⟩ := fib (K := K) v
  have key := s_SolubleTowerLemmas_St_indT ℚ K v f Y o o' ei ⟨c, ev, hY⟩ (fun w _ => ho w) ho' z
  have ct : ∀ w ∈ T, ((((lr c w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 ℚ)))).count z : ℕ) : ℤ) =
      if z ≠ 0 ∧ ‖z‖ ^ 2 < q v then o w (z ^ w.asIdeal.inertiaDeg (𝓞 ℚ)) else 0 := fun w hw => by
    obtain ⟨h0, hq⟩ := (numberFieldPlaces_aux_holds ℚ K).2.2 w
    rw [Proofs₂.ExactTransfers_c1F.cnt _ h0 _ _ (by simpa using p w 0), p, hq, show w.under (𝓞 ℚ) = v from hT.ge hw, norm_pow, pow_right_comm]
    simp only [pow_ne_zero_iff h0.ne', pow_lt_pow_iff_left₀ (sq_nonneg ‖z‖) (zero_le_two.trans ((numberFieldPlaces_residueCard_holds ℚ).1 v)) h0.ne']
  simp only [WhittakerExponentBound.ind, hT, finsum_mem_coe_finset] at key ⊢
  rw [Multiset.count_sum', Nat.cast_sum, Finset.sum_congr rfl ct]
  split_ifs with hz
  · simpa [hs.1 _] using (key hz.1).symm
  · simp

theorem local_factors_product_induction : LocalFactorsProductInduction := by
  rintro k _ _ S n τ ⟨d, -, hd⟩
  refine ⟨fun γ h h' v hv => ?_, lr_ind hd⟩
  have := s_Ra_adelesLocallyCompact k
  have A := s_lr k (unr k)
  have n1 := unr k d v _ (hd v hv)
  obtain ⟨Y, o, hY, ho, p⟩ := A.ex γ h v
  obtain ⟨W, o', hW, ho', -⟩ := A.ex _ h' v
  obtain ⟨α, hα, e1⟩ := s_SphericalZetaIntegral_St_sphX k v d _ ((ev_notMem S).mono fun u hu => ⟨_, hd u hu⟩) (hd v hv)
  have key := s_LiftsWithoutProducts_St_mulS k v _ Y.f d W _ o o' (((hY.2.and hW.2).and (ev_notMem S)).mono fun u ⟨⟨s, s'⟩, hu⟩ => by
    obtain ⟨b, hb, e2⟩ := (sat_iff hY.1).1 s
    rw [tn, e2, finsetSum_tensorMultiset] at s'
    exact ⟨b, _, hb, hd u hu, s'⟩) hα ho ho'
  refine A.eq _ v _ ⟨W, o', hW, ho', fun z => ?_⟩
  have ct : ∀ b ∈ τ v, (((lr γ v).map (b * ·)).count z : ℤ) = if z ≠ 0 ∧ ‖z‖ ^ 2 < q v then ∑ i, o i (z / b) else 0 := fun b hb => by
    have n0 : b ≠ 0 := fun h0 => by simpa [h0] using n1 b hb
    obtain ⟨x, rfl⟩ := mul_left_surjective₀ n0 z
    rw [Multiset.count_map_eq_count' _ _ (mul_right_injective₀ n0), p]
    simp [n0, n1 b hb]
  rw [tensor_comm₃, ten, Multiset.count_bind, Nat.cast_multiset_sum, Multiset.map_map, Function.comp_def, Multiset.map_congr rfl ct]
  split_ifs with hz
  · have := key z hz.1
    simp only [hW.1 _, Real.rpow_zero, ofReal_one, mul_one] at this
    rw [Finset.sum_apply, this, Multiset.sum_map_sum, ← e1]
    simp
  · simp

end GeneralLinearForms.NoTransfers
