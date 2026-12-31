import ArtinConjecture.SolubleLayers.CharacterMainConjecture.TaylorCoefficients
import ArtinConjecture.SolubleLayers.ZetaCocycles.Ramified
namespace ArtinSoluble.C.Zeta.MeasureMoments
open Z Filter Topology PowerSeries Iwasawa
variable {p : ℕ} [hp : Fact p.Prime] {W G : Type} [CommRing W] [CA.IsCNL W] [PComplete p W] {x : W →+* Ultra ℂ_[p]}
  (lt : ∀ a, ¬ IsUnit a → ‖x a‖ < 1)
include lt

theorem norm_le (a : W) : ‖x a‖ ≤ 1 := by
  by_contra! h
  have p0 : 0 < ‖x p‖ := by
    rw [map_natCast, ← map_natCast (algebraMap ℂ_[p] _), norm_pos_iff, map_ne_zero]; exact_mod_cast hp.1.ne_zero
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / ‖x p‖) h
  have := lt _ (Ideal.mul_mem_left _ (a ^ n) (PComplete.mem_maximalIdeal p W))
  rw [map_mul, map_pow, norm_mul, norm_pow] at this
  exact this.not_gt ((div_lt_iff₀ p0).1 hn)

variable [Algebra ℤ_[p] W]

theorem map_algebraMap_padicInt (c : ℤ_[p]) : x (algebraMap _ _ c) = ofZp p c := by
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto'
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (lt _ (PComplete.mem_maximalIdeal p W))) fun n => ?_))
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1 (c.appr_spec n)
  rw [eq_add_of_sub_eq hd]
  simp only [map_add, map_mul, map_pow, map_natCast, add_sub_add_right_eq_sub, ← mul_sub, norm_mul, norm_pow]
  rw [sub_eq_add_neg]
  exact mul_le_of_le_one_right (by positivity) ((IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (norm_le lt _) ((norm_neg _).trans_le (norm_ofPadicInt_le_one d))))

variable [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [IsFiniteZpModule p G] {B : Base p} {K : LimitField p}
  {π : ℕ → Form} {T : Set (Place p)} {star : Bool} {γ : K.toSubgroup →ₜ* G} (hγ : UnrOut T γ) (l : Dir p G) (n : ℕ)
include hγ

omit lt in
theorem isLimFn : IsLimFn T fun g => ofZp p (Ring.choose (l (γ g)).toAdd n) :=
  hγ.isLimFn.comp (continuous_ofPadicInt.comp ((PadicInt.continuous_choose n).comp (continuous_toAdd.comp l.continuous)))

end ArtinSoluble.C.Zeta.MeasureMoments
