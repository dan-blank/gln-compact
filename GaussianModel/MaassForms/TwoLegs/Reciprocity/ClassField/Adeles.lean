import GaussianModel.MaassForms.TwoLegs.Reciprocity.ClassField.KummerField
import GaussianModel.Foundations.Ideles.Main

noncomputable section
namespace Maass.Legs.ReciprocityClassField.ClassField
open GaussianFoundations NumberField NumberField.mixedEmbedding Filter Topology Module
open GaussianFoundations.Ideles hiding Class
open scoped Classical

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]

variable (K) in
def both : K × K →+* Adele K where
  toFun a := withArch (mixedEmbedding K a.1) (algebraMap K _ a.2)
  map_one' := by apply Adele.ext <;> simp
  map_zero' := by apply Adele.ext <;> simp
  map_mul' _ _ := by apply Adele.ext <;> simp
  map_add' _ _ := by apply Adele.ext <;> simp

@[simp] theorem arch_both (a) : arch (both K a) = mixedEmbedding K a.1 := arch_withArch ..
@[simp] theorem ev_both (v a) : ev v (both K a) = algebraMap K _ a.2 := rfl
theorem both_self (a : K) : both K (a, a) = algebraMap K _ a := Adele.ext (by simp) fun _ => rfl

theorem dense_both : DenseRange (both K) := fun z => mem_closure_iff_nhds.2 fun V o => by
  obtain ⟨N, n, sub⟩ := exists_small_subset ((continuous_sub_left z).tendsto' 0 z (sub_zero z) o)
  obtain ⟨a, d⟩ := ((InfiniteAdeleRing.ringEquiv_mixedSpace K).surjective.denseRange.comp (InfiniteAdeleRing.denseRange_algebraMap K)
    (continuous_arch.comp (Continuous.prodMk_left 0))).exists_dist_lt (arch z) (ε := (N : ℝ)⁻¹) (by positivity)
  obtain ⟨b, m⟩ := exists_add_integral (algebraMap K _ (N : K)⁻¹ * z)
  refine ⟨both K (a, -(N * b)), sub_sub_cancel z (both K _) ▸ sub ⟨?_, fun v => ?_⟩, _, rfl⟩
  · rw [map_sub, arch_both, ← dist_eq_norm, ← arch_algebraMap]; exact d.le
  · refine le_of_eq_of_le ?_ (mul_le_of_le_one_right (norm_nonneg _) (m v))
    simp only [← norm_mul, map_sub, map_add, map_mul, map_neg, ev_both, ev_algebraMap]
    rw [map_inv₀, map_natCast, mul_add, mul_inv_cancel_left₀ (mod_cast n), sub_neg_eq_add]

theorem ext_both {T : Type} [TopologicalSpace T] [T2Space T] {f g : Adele K → T} (h : ∀ a b, f (both K (a, b)) = g (both K (a, b)))
    (c : Continuous f := by fun_prop) (d : Continuous g := by fun_prop) : ∀ x, f x = g x := congrFun (dense_both.equalizer c d (funext fun _ => h ..))

theorem both_multiples {a} {N : ℕ} (n : N ≠ 0) : both K a ∈ multiples K N ↔ IsIntegral ℤ ((N : ℚ)⁻¹ • a.2) := by
  rw [isIntegral_iff, inv_natCast_smul_eq ℚ K, smul_eq_mul]
  exact forall_congr' fun v => by rw [ev_both, map_mul, map_inv₀, map_natCast, norm_mul, norm_inv, inv_mul_le_one₀ (norm_pos_iff.2 (mod_cast n))]

theorem exists_linear (f : K →ₗ[ℚ] E) : ∃ g : mixedSpace K →L[ℝ] mixedSpace E, ∀ a, g (mixedEmbedding K a) = mixedEmbedding E (f a) := by
  let g := (latticeBasis K).constr ℝ fun k => mixedEmbedding E (f (integralBasis K k))
  exact ⟨g.toContinuousLinearMap, LinearMap.congr_fun <| (integralBasis K).ext (f₁ := (g.toAddMonoidHom.comp (mixedEmbedding K).toAddMonoidHom).toRatLinearMap)
    (f₂ := (mixedEmbedding E).toAddMonoidHom.toRatLinearMap.comp f) fun k => (congrArg g (latticeBasis_apply K k).symm).trans (Basis.constr_basis ..)⟩

theorem exists_additive (f : K →ₗ[ℚ] E) (int : ∀ a, IsIntegral ℤ a → IsIntegral ℤ (f a)) :
    ∃ Φ : Adele K →+ Adele E, Continuous Φ ∧ ∀ a, Φ (both K a) = both E (f a.1, f a.2) := by
  let := IsTopologicalAddGroup.rightUniformSpace (Adele K)
  let := IsTopologicalAddGroup.rightUniformSpace (Adele E)
  have := isUniformAddGroup_of_addCommGroup (G := Adele K)
  have := isUniformAddGroup_of_addCommGroup (G := Adele E)
  have : CompleteSpace (Adele E) := IsRightUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace _
  let : UniformSpace (K × K) := .comap (both K) inferInstance
  have : IsUniformAddGroup (K × K) := .comap (both K)
  have ind : IsUniformInducing (both K) := ⟨rfl⟩
  obtain ⟨g, e⟩ := exists_linear f
  have u := uniformContinuous_of_tendsto_zero (f := (both E).toAddMonoidHom.comp (f.prodMap f).toAddMonoidHom) <| hasBasis_small.tendsto_right_iff.2 fun N n => by
    filter_upwards [ind.uniformContinuous.continuous.tendsto' 0 0 (map_zero _) (inter_mem ((isOpen_multiples n).mem_nhds (zero_mem _))
      ((g.continuous.comp continuous_arch).tendsto' 0 0 (by simp) (Metric.closedBall_mem_nhds _ (ε := (N : ℝ)⁻¹) (by positivity))))] with a ⟨m, l⟩
    exact ⟨by simpa [e] using l, (both_multiples n).2 (map_smul f .. ▸ int _ ((both_multiples n).1 m))⟩
  have c := (uniformContinuous_uniformly_extend ind dense_both u).continuous
  have eq := uniformly_extend_of_ind ind dense_both u
  generalize (ind.isDenseInducing dense_both).extend ((both E).toAddMonoidHom.comp (f.prodMap f).toAddMonoidHom) = Φ at c eq
  exact ⟨.mk' Φ (dense_both.induction_on₂ (isClosed_eq (c.comp continuous_add) (c.fst'.add c.snd')) fun a b => by rw [← map_add, eq, eq, eq, map_add]), c, eq⟩

variable (f : K →+* E)

theorem exists_continuous_adele_ringHom : ∃ Φ : Adele K →+* Adele E, Continuous Φ ∧ ∀ a, Φ (both K a) = both E (f a.1, f a.2) := by
  obtain ⟨Φ, c, (e : ∀ a, _ = (both E).comp (f.prodMap f) a)⟩ := exists_additive f.toRatAlgHom.toLinearMap fun _ => map_isIntegral_int f
  exact ⟨.mk' ⟨⟨Φ, by simpa only [map_one] using e 1⟩, dense_both.induction_on₂ (isClosed_eq (c.comp continuous_mul) (c.fst'.mul c.snd'))
    fun a b => show Φ _ = Φ _ * Φ _ by rw [← map_mul, e, e, e, map_mul]⟩ Φ.map_add, c, e⟩

def adeleMap₃ : Adele K →+* Adele E := (exists_continuous_adele_ringHom f).choose

@[fun_prop] theorem continuous_adeleMap₄ : Continuous (adeleMap₃ f) := (exists_continuous_adele_ringHom f).choose_spec.1
@[simp] theorem adeleMap_both₂ (a) : adeleMap₃ f (both K a) = both E (f a.1, f a.2) := (exists_continuous_adele_ringHom f).choose_spec.2 a
theorem adeleMap_algebraMap₆ (a) : adeleMap₃ f (algebraMap K _ a) = algebraMap E _ (f a) := by simp [← both_self]

theorem arch_adeleMap₃ {x : Adele K} {r : ℝ} (h : arch x = algebraMap ℝ _ r) : arch (adeleMap₃ f x) = algebraMap ℝ _ r := by
  obtain ⟨g, e⟩ := exists_linear f.toRatAlgHom.toLinearMap
  have : ∀ x, arch (adeleMap₃ f x) = g (arch x) := ext_both (by simp [e])
  simp only [this, h, Algebra.algebraMap_eq_smul_one, map_smul, show g 1 = 1 by simpa using e 1]

theorem exists_norm_ev_adeleMap_eq_pow (v : Place E) : ∃ e ≠ 0, ∀ x, ‖ev v (adeleMap₃ f x)‖ = ‖ev (below f v) x‖ ^ e := by
  let := f.toAlgebra
  have : v.1.LiesOver (below f v).1 := ⟨rfl⟩
  obtain ⟨e, h⟩ : ∃ e : ℕ, ∀ x, ‖ev v (adeleMap₃ f x)‖ = ‖ev (below f v) x‖ ^ e := by
    have h := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap (below f v) v
    generalize (_ * _ : ℕ) = e at h
    exact ⟨e, ext_both fun _ b => by rw [adeleMap_both₂]; exact h b⟩
  exact ⟨e, by rintro rfl; simpa using h 0, h⟩

theorem ev_adeleMap_eq_one_iff {v : Place E} {x} : ev v (adeleMap₃ f x) = 1 ↔ ev (below f v) x = 1 := (exists_norm_ev_adeleMap_eq_pow f v).elim fun e ⟨n, h⟩ => by
  simpa [n, sub_eq_zero] using congrArg (· = 0) (h (x - 1))

theorem norm_ev_adeleMap_eq_one_iff {v : Place E} {x} : ‖ev v (adeleMap₃ f x)‖ = 1 ↔ ‖ev (below f v) x‖ = 1 :=
  (exists_norm_ev_adeleMap_eq_pow f v).elim fun _ ⟨n, h⟩ => h x ▸ pow_eq_one_iff_of_nonneg (norm_nonneg _) n

theorem below_surjective : (below f).Surjective := fun v => by
  let := f.toAlgebra
  obtain ⟨P, prime, l⟩ := Ideal.nonempty_primesOver (S := 𝓞 E) v.asIdeal
  exact ⟨⟨P, prime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩, IsDedekindDomain.HeightOneSpectrum.ext l.1.symm⟩

variable {x y : Idele K} {p : ℕ}

theorem exists_classMap (Φ : Adele K →* Adele E) (c : Continuous Φ) (h : ∀ a, ∃ b, Φ (algebraMap K _ a) = algebraMap E _ b) :
    ∃ g : Cl K →ₜ* Cl E, ∀ x : Idele K, g x = (Units.map Φ x : Idele E) := by
  refine ⟨⟨QuotientGroup.map _ _ (Units.map Φ) ?_, (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (QuotientGroup.continuous_mk.comp (Units.continuous_map c))⟩,
    fun _ => rfl⟩
  rintro _ ⟨a, rfl⟩
  obtain ⟨b, e⟩ := h a
  refine ⟨.mk0 b ?_, Units.ext e.symm⟩
  rintro rfl; simpa [e] using ((a.isUnit.map (algebraMap K _)).map Φ).map arch

theorem pos_map (g : Cl K →ₜ* Cl E) (c) : pos (g c) = pos (g (real K (pos c))) := by
  obtain ⟨C, le⟩ := (Facts.isCompact_preimage_pos (K := K) (isCompact_singleton (x := 0))).exists_bound_of_continuousOn (f := (pos <| g ·)) (by fun_prop)
  by_contra n
  obtain ⟨k, l⟩ := exists_lt_nsmul (abs_sub_pos.2 n) C
  exact l.not_ge (by simpa [-Ideles.pos_div, pos_div c, pos_div (g c)] using le ((c / real K (pos c)) ^ k))

variable (p x) in
structure UnitAt : Prop where
  arch : arch x.1 = 1
  norm (v) : ‖ev v x.1‖ = 1
  off (v : Place K) : ↑p ∉ v.asIdeal → ev v x.1 = 1

theorem mem_unitsAt {c} : c ∈ unitsAt K p ↔ ∃ x : Idele K, UnitAt x p ∧ (x : Cl K) = c := exists_congr fun x => and_congr_left' ⟨fun ⟨a, b⟩ =>
  ⟨(mem_level.1 a).1, fun v => (a.2 v).1, fun v n => congrArg Units.val (b v n)⟩, fun h =>
  ⟨mem_level.2 ⟨h.1, fun v => ⟨h.2 v, (norm_sub_le_max ..).trans (by simp [h.2])⟩⟩, fun v n => Units.ext (h.3 v n)⟩⟩

theorem arch_adeleMap_eq_one {x} (h : arch x = 1) : arch (adeleMap₃ f x) = 1 := (arch_adeleMap₃ f (h.trans (map_one _).symm)).trans (map_one _)

theorem UnitAt.map (h : UnitAt x p) : UnitAt (Units.map (adeleMap₃ f).toMonoidHom x) p :=
  ⟨arch_adeleMap_eq_one f h.1, fun _ => (norm_ev_adeleMap_eq_one_iff f).2 (h.2 _), fun _ n => (ev_adeleMap_eq_one_iff f).2 (h.3 _ (by simpa))⟩

theorem adeleMap_mem_level {M} (h : x ∈ level K M) : Units.map (adeleMap₃ f).toMonoidHom x ∈ level E M := by
  obtain ⟨a, b⟩ := mem_level.1 h
  refine mem_level.2 ⟨arch_adeleMap_eq_one f a, fun v => ⟨(norm_ev_adeleMap_eq_one_iff f).2 (b _).1, ?_⟩⟩
  obtain ⟨e, -, k⟩ := exists_norm_ev_adeleMap_eq_pow f v
  simpa using (k (x.1 - 1)).trans_le ((pow_le_pow_left₀ (norm_nonneg _) (by simpa using (b _).2) e).trans (k M).ge)

theorem exists_class : ∃ g : Cl K →ₜ* Cl E, (∀ x : Idele K, g x = (Units.map (adeleMap₃ f).toMonoidHom x : Idele E)) ∧ (∀ t, g (real K t) = real E (finrank ℚ E / finrank ℚ K * t)) ∧
    ∀ p, ∀ u ∈ unitsAt K p, g u ∈ unitsAt E p := by
  obtain ⟨g, e⟩ := exists_classMap (adeleMap₃ f).toMonoidHom (continuous_adeleMap₄ f) fun a => ⟨_, adeleMap_algebraMap₆ f a⟩
  refine ⟨g, e, fun t => (e _).trans (congrArg _ (Units.ext (Adele.ext ((arch_adeleMap₃ f (arch_realIdele t)).trans ?_) fun v => (ev_adeleMap_eq_one_iff f).2 rfl))), fun p u m => ?_⟩
  · have := finrank_pos (R := ℚ) (M := E)
    rw [arch_realIdele]; congr 2; field_simp
  · obtain ⟨x, h, rfl⟩ := mem_unitsAt.1 m
    exact mem_unitsAt.2 ⟨_, h.map f, (e x).symm⟩

end Maass.Legs.ReciprocityClassField.ClassField
