import ArtinConjecture.SolubleLayers.BoundaryPoints.Setting

noncomputable section

namespace ArtinSoluble.Z.ZetaCocycleBoundary

open Filter Topology ArtinSoluble.D IsLocalRing
open PadicHodge (Qp)

section
variable {A R C ι : Type} [CommRing A] [IsLocalRing A]

def Cont [Norm R] (y : A → R) : Prop := ∀ r > 0, ∃ m : ℕ, ∀ a ∈ maximalIdeal A ^ m, ‖y a‖ ≤ r

theorem cont_of_bounded [IsNoetherianRing A] [NormedCommRing R] (x : A →+* R) {M : ℝ} (b : ∀ a, ‖x a‖ ≤ M)
    (h : maximalIdeal A ≤ Ideal.span {a | Tendsto (fun n : ℕ => x a ^ n) atTop (𝓝 0)}) : Cont x := fun r hr => by
  obtain ⟨s, hs, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := A)
    {a | Tendsto (fun n : ℕ => x a ^ n) atTop (𝓝 0)}).1 (IsNoetherian.noetherian _)
  have t := tendsto_finsetSum Finset.univ fun (a : s) _ => (hs a.2).norm.const_mul M
  obtain ⟨n, hn⟩ := (t.eventually_le_const (u := r) (by simpa)).exists
  refine (Ideal.exists_pow_le_of_le_radical_of_fg (J := .span (.range fun a : s => a.1 ^ n)) (h.trans (e.trans_le
    (Ideal.span_le.2 fun a ha => ⟨n, Ideal.subset_span ⟨⟨a, ha⟩, rfl⟩⟩))) (IsNoetherian.noetherian _)).imp fun m le a ha => ?_
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 (le ha)
  simp only [map_sum, map_mul, map_pow]
  exact (norm_sum_le_of_le _ fun a _ => norm_mul_le_of_le (b _) le_rfl).trans hn

open scoped Matrix.Norms.Operator
variable [NormedField C] [CommRing R] [Algebra C R] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι C R)

end

variable {p : ℕ} [Fact p.Prime] {D : Fields p} {Y : Fam D}

theorem isIntegral_of_norm_le {z : Qp p} (h : ‖z‖ ≤ 1) : IsIntegral ℤ_[p] z := by
  have m := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) z)
  obtain ⟨P, e, -, hP⟩ := Polynomial.lifts_and_degree_eq_and_monic (f := algebraMap ℤ_[p] ℚ_[p])
    ((Polynomial.lifts_iff_coeff_lifts (minpoly ℚ_[p] z)).2 fun n => ⟨⟨_, (spectralValue_le_one_iff m).1 h n⟩, rfl⟩) m
  exact ⟨P, hP, by rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap ℚ_[p], e, minpoly.aeval]⟩

theorem isUnit_of_inv {S k : Type} [CommRing S] [Field k] [Algebra S k] (inj : Function.Injective (algebraMap S k)) {a : S}
    (h : algebraMap S k a ≠ 0) (i : IsIntegral S (algebraMap S k a)⁻¹) : IsUnit a :=
  (RingHom.IsIntegral.isLocalHom (f := algebraMap S (integralClosure S k)) integralClosure.isIntegral
    fun _ _ e => inj (congrArg Subtype.val e)).1 a (isUnit_iff_exists_inv.2 ⟨⟨_, i⟩, Subtype.ext (mul_inv_cancel₀ h)⟩)

theorem norm_pt_lt (x : Y.Pt) {a} (ha : a ∈ maximalIdeal Y.𝕋) : ‖x a‖ < 1 := by
  by_contra! h
  obtain ⟨E, -, e⟩ := Y.O_range
  let S := x.toRingHom.range
  have i : IsIntegral S (x a)⁻¹ := (isIntegral_of_norm_le (by rw [norm_inv]; exact inv_le_one_of_one_le₀ h)).map_of_comp_eq
    ((algebraMap ℤ_[p] (Qp p)).codRestrict S fun z =>
      (e.ge ⟨E.algebraMap_mem z, (norm_algebraMap' (Qp p) (z : ℚ_[p])).trans_le z.2⟩).elim fun o k => ⟨_, (x.commutes o).trans k⟩)
    (.id _) rfl (a := (x a)⁻¹)
  have u : IsUnit (x.toRingHom.rangeRestrict a) :=
    isUnit_of_inv (k := Qp p) Subtype.val_injective (norm_pos_iff.1 (one_pos.trans_le h)) i
  have := IsLocalHom.of_surjective _ x.toRingHom.rangeRestrict_surjective
  exact ha (isUnit_of_map_unit x.toRingHom.rangeRestrict _ u)

theorem norm_O (o : Y.O) : ‖algebraMap _ (Qp p) o‖ ≤ 1 := Y.O_range.elim fun _ e => (e.2.le ⟨o, rfl⟩).2

theorem x₀_sub (a : Y.𝕋) : Y.x₀ (a - algebraMap Y.O _ (Y.origin a)) = 0 := by rw [map_sub, AlgHom.commutes]; exact sub_self _

theorem norm_pt_le (x : Y.Pt) (a) : ‖x a‖ ≤ 1 := by
  rw [← sub_add_cancel a (algebraMap Y.O _ (Y.origin a)), map_add, x.commutes]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_pt_lt x fun u => (u.map Y.x₀).ne_zero (x₀_sub a)).le (norm_O _))

theorem cont_pt (x : Y.Pt) : Cont x := cont_of_bounded x.toRingHom (norm_pt_le x) fun _ ha =>
  Ideal.subset_span (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_pt_lt x ha))

end ArtinSoluble.Z.ZetaCocycleBoundary
