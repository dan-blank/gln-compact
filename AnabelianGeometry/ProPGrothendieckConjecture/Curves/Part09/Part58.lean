import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part57

noncomputable section
namespace ProPGrothendieck.CurveTowers.O
open PowerSeries Finset IntermediateField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [Algebra (Qb p) K] {R : Subalgebra (Qb p) K} {d : Derivation (Qb p) K K} {z : K → ℂ_[p]} {r : K}
theorem tlP.gam (h : tlP R d z r) (zr : ‖z r‖ < 1) : ∃ (k : Type) (_ : Field k) (_ : CharP k p) (Γ : Subring (K × k⟦X⟧)), (∀ G, (0, G) ∈ Γ → G = 0) ∧
    tlN p Γ {b | b ∈ R ∧ ∃ M, isBoundedOnDisc (3 / 2) M (seriesExpansionOfElement d z b)} ∧ (∀ c : Qb p, ‖c‖ ≤ 1 → ∃ γ, (algebraMap _ K c, .C γ) ∈ Γ ∧ (‖c‖ < 1 → γ = 0)) ∧
    (∀ γ, ∃ c : Qb p, ‖c‖ ≤ 1 ∧ (algebraMap _ K c, .C γ) ∈ Γ) ∧ (r, .X) ∈ Γ ∧ (∀ a ∈ R, (∀ n, ‖coeff n (seriesExpansionOfElement d z a)‖ ≤ 1) → ∃ G, (a, G) ∈ Γ) ∧
    (∀ a ∈ R, (∀ n, ‖coeff n (seriesExpansionOfElement d z a - X ^ 2)‖ < 1) → (a, X ^ 2) ∈ Γ) ∧
    ∀ (τ : RingAut K) (g : padicAbsGaloisGroup p), (∀ a ∈ R, τ a ∈ R) → (∀ c, τ (algebraMap _ _ c) = algebraMap _ _ (g c)) → (∀ a ∈ R, z (τ a) = g • z a) → (∀ c, ‖c‖ ≤ 1 → ‖g c - c‖ < 1) →
      ‖coeff 1 (seriesExpansionOfElement d z (τ r))‖ ≤ 1 → (∀ n ≥ 2, ‖coeff n (seriesExpansionOfElement d z (τ r))‖ < 1) → ∃ α, ∀ a G, (a, G) ∈ Γ → (τ a, rescale α G) ∈ Γ := by
  obtain ⟨k, _, _, Γ, g1, g2, g3, g4⟩ := exists_reduction_subring_powerSeries p
  have g5 : ∀ f G f', (f, G) ∈ Γ → (∀ n, ‖coeff n (f' - f)‖ < 1) → (f', G) ∈ Γ := fun f G f' m o => by
    obtain ⟨G', m'⟩ := g2 _ fun n => (o n).le
    obtain rfl : G' = 0 := PowerSeries.ext fun n => (g1 _ _ m' n).2.1.1 (o n)
    simpa using Γ.add_mem m m'
  have g6 : ∀ c c' γ, (C c, C γ) ∈ Γ → ‖c' - c‖ < 1 → (C c', C γ) ∈ Γ := fun c c' γ m o => g5 _ _ _ m fun n => by
    rw [← map_sub, coeff_C]; split_ifs <;> simp [o]
  have g7 : ∀ c, ‖c‖ ≤ 1 → ∃ γ, (C c, C γ) ∈ Γ ∧ (‖c‖ < 1 → γ = 0) := fun c o => by
    obtain ⟨G, m⟩ := g2 (C c) fun n => by rw [coeff_C]; split_ifs <;> simp [o]
    have := (g1 _ _ m 0).2
    rw [coeff_zero_C] at this
    exact ⟨_, this.2, this.1.1⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : Subring (K × k⟦X⟧), ∀ a G, (a, G) ∈ Δ ↔ a ∈ R ∧ (seriesExpansionOfElement d z a, G) ∈ Γ :=
    ⟨(Γ.comap (h.hom.toRingHom.prodMap (RingHom.id _))).map (R.val.toRingHom.prodMap (RingHom.id _)), fun a G => ⟨by
      rintro ⟨⟨x, y⟩, m, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨x.2, m⟩, fun ⟨m, o⟩ => ⟨(⟨a, m⟩, G), by exact o, by rfl⟩⟩⟩
  refine ⟨k, inferInstance, inferInstance, Δ, fun G m => ?_, fun ι _ a ha a0 => ?_, fun c o => ?_, fun γ => ?_, ?_, fun a m o => ?_, fun a m o => ?_, fun τ g tR tc tz ig t1 t2 => ?_⟩
  · rw [hΔ, show seriesExpansionOfElement d z 0 = 0 from map_zero h.hom] at m
    exact PowerSeries.ext fun n => (g1 _ _ m.2 n).2.1.1 (by simp)
  · choose n hn using fun i => (ha i).2.choose_spec.mx
    obtain ⟨j, hj⟩ := Function.ne_iff.1 a0
    obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => ‖coeff (n i) (seriesExpansionOfElement d z (a i))‖) ⟨j, mem_univ j⟩
    have mx : ∀ j m, ‖coeff m (seriesExpansionOfElement d z (a j))‖ ≤ ‖coeff (n i) (seriesExpansionOfElement d z (a i))‖ := fun j m => (hn j m).trans (hi j (mem_univ j))
    have x0 : coeff (n i) (seriesExpansionOfElement d z (a i)) ≠ 0 := fun e => h.inj (ha j).1 hj (PowerSeries.ext fun m => by simpa [e] using mx j m)
    obtain ⟨c, -, hc⟩ := exists_algebraic_norm_sub_lt_norm x0
    have c0 : 0 < ‖c‖ := hc ▸ norm_pos_iff.2 x0
    have nc : ∀ j m, ‖coeff m (seriesExpansionOfElement d z (c⁻¹ • a j))‖ = ‖coeff m (seriesExpansionOfElement d z (a j))‖ / ‖c‖ := fun j m => by
      rw [h.smul (ha j).1, coeff_C_mul, norm_mul, PadicComplex.norm_extends, norm_inv, inv_mul_eq_div]
    have : ∀ j, ∃ P : Polynomial k, (seriesExpansionOfElement d z (c⁻¹ • a j), (P : k⟦X⟧)) ∈ Γ := fun j => by
      obtain ⟨G, m⟩ := g2 (seriesExpansionOfElement d z (c⁻¹ • a j)) fun m => by rw [nc, div_le_one c0, hc]; exact mx j m
      obtain ⟨N, hN⟩ := (ha j).2.choose_spec.ev c0
      refine ⟨trunc N G, ?_⟩
      convert m using 2
      ext m'
      rw [Polynomial.coeff_coe, coeff_trunc]
      split_ifs with o
      · rfl
      · exact ((g1 _ _ m m').2.1.1 (by rw [nc, div_lt_one c0]; exact hN _ (not_lt.1 o))).symm
    choose P hP using this
    refine ⟨c⁻¹, inv_ne_zero (norm_pos_iff.1 c0), P, fun e => ?_, fun j => (hΔ _ _).2 ⟨R.smul_mem (ha j).1 _, hP j⟩⟩
    have := (g1 _ _ (hP i) (n i)).2.1.2 (by simp [e])
    rw [nc, ← hc, div_self c0.ne'] at this
    exact lt_irrefl _ this
  · simpa [hΔ, h.con] using g7 c (by simpa using o)
  · obtain ⟨c, m⟩ := g4 γ
    obtain ⟨c', o⟩ := exists_algebraic_norm_sub_lt c one_pos
    have m' := g6 _ c' _ m (by rwa [norm_sub_rev])
    exact ⟨c', by simpa using (g1 _ _ m' 0).1, (hΔ _ _).2 ⟨R.algebraMap_mem _, h.con c' ▸ m'⟩⟩
  · refine (hΔ _ _).2 ⟨h.rm, g5 _ _ _ g3 fun n => ?_⟩
    rw [h.par, add_sub_cancel_right, coeff_C]; split_ifs <;> simp [zr]
  · obtain ⟨G, m'⟩ := g2 _ o
    exact ⟨G, (hΔ _ _).2 ⟨m, m'⟩⟩
  · exact (hΔ _ _).2 ⟨m, g5 _ _ _ (Γ.pow_mem g3 2) o⟩
  obtain ⟨α, ha, -⟩ := g7 _ t1
  have ht : (seriesExpansionOfElement d z (τ r) - C (z (τ r)), C α * X) ∈ Γ := g5 _ _ _ (Γ.mul_mem ha g3) fun n => by
    rcases n with _ | _ | n
    · simp [constantCoeff_seriesExpansionOfElement]
    · simp [coeff_C]
    · simpa [coeff_C, coeff_X] using t2 (n + 1 + 1) (by omega)
  have ig' : ∀ x : ℂ_[p], ‖x‖ ≤ 1 → ‖g • x - x‖ < 1 := fun x o => by
    obtain ⟨c, hc⟩ := exists_algebraic_norm_sub_lt x one_pos
    have c1 : ‖c‖ ≤ 1 := by
      have := IsUltrametricDist.norm_add_le_max x (-(x - c))
      rw [norm_neg, neg_sub, add_sub_cancel, PadicComplex.norm_extends] at this
      exact this.trans (max_le o hc.le)
    rw [show g • x - x = g • (x - c) + (((g c - c : Qb p) : ℂ_[p]) + -(x - c)) by rw [padicAbsGalois_smul_def, padicAbsGalois_smul_def, map_sub, galoisExtendCompletion_coe, UniformSpace.Completion.coe_sub]; ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rwa [norm_padicAbsGalois_smul]) ((IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (by rw [PadicComplex.norm_extends]; exact ig c c1) (by rwa [norm_neg]))))
  refine ⟨α, fun a G m => ?_⟩
  obtain ⟨m, mG⟩ := (hΔ _ _).1 m
  have hS : ∀ n, (∑ j ∈ range (n + 1), C (g • coeff j (seriesExpansionOfElement d z a)) * (seriesExpansionOfElement d z (τ r) - C (z (τ r))) ^ j, ∑ j ∈ range (n + 1), C (coeff j G) * (C α * X) ^ j) ∈ Γ := fun n => by
    rw [prod_mk_sum]
    refine sum_mem fun j _ => ?_
    rw [← Prod.mk_mul_mk, ← Prod.pow_mk]
    exact Γ.mul_mem (g6 _ _ _ (g1 _ _ mG j).2.2 (ig' _ (g1 _ _ mG j).1)) (Γ.pow_mem ht j)
  obtain ⟨G', m'⟩ := g2 (seriesExpansionOfElement d z (τ a)) fun n => by rw [h.sb tR tc tz m]; exact (g1 _ _ (hS n) n).1
  refine (hΔ _ _).2 ⟨tR _ m, ?_⟩
  convert m' using 2
  ext n
  have := (g1 _ _ (Γ.sub_mem m' (hS n)) n).2.1.1 (by simp only [map_sub, h.sb tR tc tz m n]; simp)
  simp only [map_sub, sub_eq_zero] at this
  rw [this, coeff_rescale]
  simp [mul_pow, ← map_pow, coeff_X_pow, mul_comm]
end ProPGrothendieck.CurveTowers.O
