import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Statements
import AnabelianGeometry.ProPGrothendieckConjecture.LineCharacters.PlacesOfLine
import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part12
import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part06
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FieldTheory.Resolvent.Eigenvector
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.RootsOfUnity
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.LiftingFiniteQuotients
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LevelMaps

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open IntermediateField Polynomial ProPGrothendieck.FinitelyGeneratedFields
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {p : ℕ} [hp : Fact p.Prime]
omit hp in
theorem exists_place_inertia_of_point_inertia [IsAlgClosed F] (A : Finset Ω) {t : Ω} (ht : t ∈ A) (n : Transcendental F t) [Algebra.IsAlgebraic F⟮t⟯ Ω] (m : Ideal (integralClosure (Algebra.adjoin F (A : Set Ω)) Ω)) (hm : m.IsMaximal)
    (s : Ω ≃ₐ[adjoin F (A : Set Ω)] Ω) (h : ∀ y z : integralClosure (Algebra.adjoin F (A : Set Ω)) Ω, z.1 = s y → z - y ∈ m) :
    ∃ (V : ValuationSubring Ω) (a : F), (∀ c, algebraMap F Ω c ∈ V) ∧ V.valuation (t - algebraMap F Ω a) < 1 ∧ In V s := by
  let R := integralClosure (Algebra.adjoin F (A : Set Ω)) Ω
  obtain ⟨V, v1, v2⟩ := Ideal.image_subset_nonunits_valuationSubring (A := R.toSubring) m hm.ne_top
  replace v1 : ∀ x ∈ R, x ∈ V := v1
  have v3 : ∀ x ∈ R, V.valuation x ≤ 1 := fun x o => (V.valuation_le_one_iff x).2 (v1 x o)
  replace v2 : ∀ y ∈ m, V.valuation y.1 < 1 := fun y o => V.mem_nonunits_iff.1 (v2 ⟨y, o, rfl⟩)
  have : Algebra.FiniteType F (Algebra.adjoin F (A : Set Ω)) := (Subalgebra.fg_iff_finiteType _).1 ⟨A, rfl⟩
  have r : ∀ f : F[X], aeval t f ∈ R := fun f => R.algebraMap_mem ⟨_, Algebra.adjoin_mono (by simpa using ht) (aeval_mem_adjoin_singleton F t)⟩
  obtain ⟨a, l⟩ := MarkedExtensions₂.exists_sub_algebraMap_mem_maximal (k := F) (S := Algebra.adjoin F (A : Set Ω)) m ⟨t, by simpa using r X⟩
  replace l : V.valuation (t - algebraMap F Ω a) < 1 := v2 _ l
  have hA : ∀ c, algebraMap F Ω c ∈ V := fun c => v1 _ (by simpa using r (C c))
  have i : ∀ y ∈ R, V.valuation (s y - y) < 1 := fun y o => v2 _ (h ⟨y, o⟩ ⟨s y, IsIntegral.map_of_comp_eq (RingHom.id _) (s : Ω →+* Ω)
    (RingHom.ext fun c : Algebra.adjoin F (A : Set Ω) => (s.commutes ⟨c.1, algebra_adjoin_le_adjoin _ _ c.2⟩).symm) o⟩ rfl)
  refine ⟨V, a, hA, l, fun x hx => ?_⟩
  obtain ⟨f, f0, e⟩ := (isAlgebraic_adjoin_iff_top.1 (inferInstance : Algebra.IsAlgebraic F⟮t⟯ Ω)).1 x
  obtain ⟨f, rfl⟩ := map_surjective (algEquivOfTranscendental F t n : F[X] →+* _) (algEquivOfTranscendental F t n).surjective f
  obtain ⟨j, P, d, rfl⟩ := WfDvdMonoid.max_power_factor' (a₀ := f) (x := C (X - C a)) (by rintro rfl; simp at f0) (mt isUnit_C.1 (not_isUnit_X_sub_C a))
  let q := P.map (aeval t : F[X] →ₐ[F] Ω).toRingHom
  have hq : q.eval x = 0 := by
    rw [aeval_def, eval₂_map, show (algebraMap (Algebra.adjoin F {t}) Ω).comp (algEquivOfTranscendental F t n : F[X] →+* Algebra.adjoin F {t}) = (aeval t : F[X] →ₐ[F] Ω).toRingHom from RingHom.ext fun c => by simp, eval₂_mul, eval₂_pow, eval₂_C] at e
    rw [eval_map]
    exact (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ fun o => n ⟨_, X_sub_C_ne_zero a, o⟩)
  have hc : ∀ i, q.coeff i ∈ R := fun i => by rw [coeff_map]; exact r _
  have : IsIntegrallyClosedIn R.toSubring Ω := inferInstanceAs (IsIntegrallyClosedIn R Ω)
  have hs : ∀ k, (divX^[k] q).eval x ∈ R := fun k => by_contra fun o => by
    obtain ⟨U, u1, u2⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := R.toSubring) o
    exact u2 (eval_divX_iterate_mem_of_root₂ q x hq U (fun i => u1 (hc i)) k)
  obtain ⟨b, b1, b2, b3⟩ : ∃ b ∈ R, ¬ V.valuation b < 1 ∧ b * x ∈ R := by
    by_contra hn
    have h1 : ∀ k, V.valuation ((divX^[k] q).eval x) < 1 := by
      rintro (_ | k)
      · simp [hq]
      · by_contra o
        exact hn ⟨_, hs _, o, by rw [eval_divX_iterate_succ_mul]; exact sub_mem (hs _) (hc _)⟩
    refine d ((C_dvd_iff_dvd_coeff _ _).2 fun i => dvd_iff_isRoot.2 (by_contra fun o => ?_))
    obtain ⟨w, u⟩ := X_sub_C_dvd_sub_C_eval (p := P.coeff i) (a := a)
    have : V.valuation ((divX^[i + 1] q).eval x * x) < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' ((V.valuation_le_one_iff x).2 hx)) (h1 _)
    have := V.valuation.map_sub_lt (h1 i) this
    rw [eval_divX_iterate_succ_mul, sub_sub_cancel, coeff_map, eq_add_of_sub_eq u] at this
    refine this.ne (Eq.trans (by simp) (FreeGroupTowers.valuation_add_algebraMap_eq_one V hA (u := (t - algebraMap F Ω a) * aeval t w) ?_ o))
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (v3 _ (r w))) l
  replace b2 := le_antisymm (v3 b b1) (not_lt.1 b2)
  have b4 : V.valuation (s b) = 1 := by rw [← sub_add_cancel (s b) b, Valuation.map_add_eq_of_lt_right _ (b2 ▸ i b b1), b2]
  have : V.valuation (b * (s (b * x) - b * x) - b * x * (s b - b)) < 1 := V.valuation.map_sub_lt (by rw [map_mul, b2, one_mul]; exact i _ b3)
    (by rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (v3 _ b3)) (i b b1))
  rwa [show b * (s (b * x) - b * x) - b * x * (s b - b) = b * s b * (s x - x) by rw [map_mul]; ring, map_mul, map_mul, b2, b4, one_mul, one_mul] at this
end ProPGrothendieck.IR.SingleIrreducibleLayer
