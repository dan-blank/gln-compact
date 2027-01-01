import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.CommonZero

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open MvPolynomial AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField Matrix
theorem is1_frac {R M M' : Type} [CommRing R] [Field M] [Field M'] (φ : R →+* M) (φ' : R →+* M') (hk : ∀ p, φ p = 0 ↔ φ' p = 0)
    (hs : ∀ z, ∃ a b, z = φ a / φ b) (hs' : ∀ z, ∃ a b, z = φ' a / φ' b) : ∃ θ : M ≃+* M', ∀ p, θ (φ p) = φ' p := by
  let S := R ⧸ RingHom.ker φ
  let _ : Algebra S M := (RingHom.kerLift φ).toAlgebra
  let _ : Algebra S M' := (Ideal.Quotient.lift (RingHom.ker φ) φ' fun p hp => (hk p).1 hp).toAlgebra
  have : FaithfulSMul S M := (faithfulSMul_iff_algebraMap_injective S M).2 (RingHom.kerLift_injective φ)
  have : FaithfulSMul S M' := (faithfulSMul_iff_algebraMap_injective S M').2
    (RingHom.lift_injective_of_ker_le_ideal _ _ fun p hp => (hk p).2 hp)
  have : IsFractionRing S M := IsFractionRing.of_field S M fun z => by
    obtain ⟨a, b, e⟩ := hs z
    exact ⟨Ideal.Quotient.mk _ a, Ideal.Quotient.mk _ b, e⟩
  have : IsFractionRing S M' := IsFractionRing.of_field S M' fun z => by
    obtain ⟨a, b, e⟩ := hs' z
    exact ⟨Ideal.Quotient.mk _ a, Ideal.Quotient.mk _ b, e⟩
  exact ⟨(IsLocalization.algEquiv (nonZeroDivisors S) M M').toRingEquiv, fun p =>
    (IsLocalization.algEquiv (nonZeroDivisors S) M M').commutes (Ideal.Quotient.mk _ p)⟩
variable {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
  {T : BranchedGaloisCover k Q} {h : ℕ} {ω : Fin h → T.KK}
theorem is1_rel (H : placesConstantsAndValues T) (hh : 2 ≤ h) (hω : LinearIndependent k ω) (p : MvPolynomial (Fin h × Fin h) k) :
    aeval (fun x => ω x.1 / ω x.2) p = 0 ↔ ∀ y, (∃ P, Im T ω P y) → (∀ i, y i ≠ 0) → eval (fun x => y x.1 / y x.2) p = 0 := by
  have key : ∀ P y, Im T ω P y → (∀ i, y i ≠ 0) → hasValueAtPlace₂ P (aeval (fun x => ω x.1 / ω x.2) p) (eval (fun x => y x.1 / y x.2) p) := by
    rintro P y ⟨-, z, hz⟩ hy
    refine cg_aeval (fun x => ?_) p
    have h1 := valuation_eq_one_of_hasValueAtPlace (hz x.1) (hy _)
    have h0 : z ≠ 0 := by rintro rfl; simp at h1
    have := hasValueAtPlace_mul (hz x.1) (hasValueAtPlace_inv (hz x.2) (hy _))
    rwa [← div_eq_mul_inv, ← div_eq_mul_inv, mul_div_mul_left _ _ h0] at this
  refine ⟨fun e y ⟨P, hy⟩ h0 => (value_eq_zero_iff_valuation_lt_one (key P y hy h0)).2 (by simp [e]), fun hp => ?_⟩
  have hij : (⟨0, by omega⟩ : Fin h) ≠ ⟨1, by omega⟩ := by simp
  obtain ⟨P, hP⟩ := exists_place_regular_of_finite H (algebraMap_ne_div_of_linearIndependent hω hij) ((Set.finite_range fun x : Fin h × Fin h => ω x.1 / ω x.2).insert (1 / aeval (fun x => ω x.1 / ω x.2) p))
  obtain ⟨y, hy⟩ := exists_linearSystem_image_at_place H hh hω.ne_zero P
  have h0 : ∀ i, y i ≠ 0 := fun i e => by
    obtain ⟨j, hj⟩ := (dotProduct_eq_zero_iff_valuation_sum_lt hy (Pi.single i 1)).1 (by simpa using e)
    have e1 : ∑ l, (Pi.single i 1 : Fin h → k) l • ω l = ω i := by simp [Pi.single_apply]
    rw [e1] at hj
    exact ((valuation_lt_iff_eq_zero_or_div_notMem (hω.ne_zero j)).1 hj).elim (hω.ne_zero i) fun h1 => h1 (hP (Or.inr ⟨(j, i), rfl⟩))
  have h2 := (value_eq_zero_iff_valuation_lt_one (key P y hy h0)).1 (hp y ⟨P, hy⟩ h0)
  rw [← map_one P.1.valuation] at h2
  exact ((valuation_lt_iff_eq_zero_or_div_notMem one_ne_zero).1 h2).resolve_right fun h3 => h3 (hP (Or.inl rfl))
omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] in
theorem is1_gen {M : IntermediateField k T.KK} (e : rt T ω = M) : ∃ φ : MvPolynomial (Fin h × Fin h) k →+* M,
    (∀ p, (φ p).1 = aeval (fun x => ω x.1 / ω x.2) p) ∧ ∀ z, ∃ a b, z = φ a / φ b := by
  subst e
  have e : rt T ω = IntermediateField.adjoin k (Set.range fun x : Fin h × Fin h => ω x.1 / ω x.2) := by
    unfold rt; congr 1; ext z; simp [eq_comm]
  have hm : ∀ p : MvPolynomial (Fin h × Fin h) k, aeval (fun x => ω x.1 / ω x.2) p ∈ rt T ω := fun p => by
    rw [e, IntermediateField.mem_adjoin_range_iff]; exact ⟨p, 1, by simp⟩
  refine ⟨(aeval (R := k) fun x : Fin h × Fin h => ω x.1 / ω x.2).toRingHom.codRestrict (rt T ω) hm, fun _ => rfl, fun z => ?_⟩
  obtain ⟨a, b, h1⟩ := (IntermediateField.mem_adjoin_range_iff k _ z.1).1 (e.le z.2)
  exact ⟨a, b, Subtype.ext h1⟩
end ProPGrothendieck.SurfaceActionLimitTower.C
