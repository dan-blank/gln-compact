import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.GoodReduction.Defs
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.Main
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.AbelianCoordinates

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence Polynomial
open ProPGrothendieck.NodalCurveReduction (IsResidueMap₂)
open scoped Pointwise Classical
section
variable {k M : Type} [Field k] [Field M] [Algebra k M] {x y : M}
theorem valuation_aeval_eq_pow_natDegree {R : ValuationSubring M} (c : ∀ a, algebraMap k M a ∈ R) (h : x ∉ R) {f : k[X]} (f0 : f ≠ 0) : R.valuation (aeval x f) = R.valuation x ^ f.natDegree := by
  have h1 : 1 < R.valuation x := not_le.1 (mt (R.valuation_le_one_iff x).1 h)
  have l := leadingCoeff_ne_zero.2 f0
  have e : R.valuation (f.coeff f.natDegree • x ^ f.natDegree) = R.valuation x ^ f.natDegree := by
    have := (R.valuation_le_one_iff _).2 (c f.leadingCoeff⁻¹)
    rw [map_inv₀, map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff] using l)] at this
    rw [Algebra.smul_def, map_mul, map_pow, coeff_natDegree, le_antisymm ((R.valuation_le_one_iff _).2 (c _)) this, one_mul]
  rw [aeval_eq_sum_range, Finset.sum_range_succ, Valuation.map_add_eq_of_lt_right _ (Valuation.map_sum_lt _ (e ▸ pow_ne_zero _ (zero_lt_one.trans h1).ne') fun i hi => ?_), e]
  rw [e, Algebra.smul_def, map_mul, map_pow]
  exact (mul_le_of_le_one_left' ((R.valuation_le_one_iff _).2 (c _))).trans_lt (pow_lt_pow_right₀ h1 (Finset.mem_range.1 hi))
theorem unique_pole_of_odd_natDegree {f : k[X]} (e : y ^ 2 = aeval x f) (o : Odd f.natDegree) (tp : k⟮x, y⟯ = ⊤) (z : M) : ∃ S : Prop, ∀ R : ValuationSubring M, (∀ a, algebraMap k M a ∈ R) → x ∉ R → (z ∈ R ↔ S) := by
  have f0 : f ≠ 0 := fun h => by simp [h] at o
  have gt : ∀ R : ValuationSubring M, x ∉ R → 1 < R.valuation x := fun R h => not_le.1 (mt (R.valuation_le_one_iff x).1 h)
  have nf : ∀ w ∈ Algebra.adjoin k {x, y}, w = 0 ∨ ∃ n : ℕ, ∀ R : ValuationSubring M, (∀ a, algebraMap k M a ∈ R) → x ∉ R → R.valuation w ^ 2 = R.valuation x ^ n := by
    intro w hw
    obtain ⟨p, q, rfl⟩ : ∃ p q : k[X], w = aeval x p + aeval x q * y := by
      induction hw using Algebra.adjoin_induction with
      | mem w hw => exact hw.elim (fun h => ⟨X, 0, by simp [h]⟩) fun h => ⟨0, 1, by simpa using h⟩
      | algebraMap r => exact ⟨C r, 0, by simp⟩
      | add _ _ _ _ a b => obtain ⟨⟨p, q, rfl⟩, r, s, rfl⟩ := And.intro a b; exact ⟨p + r, q + s, by simp only [map_add]; ring⟩
      | mul _ _ _ _ a b => obtain ⟨⟨p, q, rfl⟩, r, s, rfl⟩ := And.intro a b; exact ⟨p * r + q * s * f, p * s + q * r, by simp only [map_add, map_mul, ← e]; ring⟩
    have a : p ≠ 0 → ∀ R : ValuationSubring M, (∀ a, algebraMap k M a ∈ R) → x ∉ R → R.valuation (aeval x p) ^ 2 = R.valuation x ^ (p.natDegree * 2) := fun h R c m => by rw [valuation_aeval_eq_pow_natDegree c m h, pow_mul]
    have b : q ≠ 0 → ∀ R : ValuationSubring M, (∀ a, algebraMap k M a ∈ R) → x ∉ R → R.valuation (aeval x q * y) ^ 2 = R.valuation x ^ (q.natDegree * 2 + f.natDegree) := fun h R c m => by
      rw [map_mul, mul_pow, ← map_pow _ y, e, valuation_aeval_eq_pow_natDegree c m h, valuation_aeval_eq_pow_natDegree c m f0, pow_add, pow_mul]
    by_cases p0 : p = 0 <;> by_cases q0 : q = 0
    · simp [p0, q0]
    · exact .inr ⟨_, by simpa only [p0, map_zero, zero_add] using b q0⟩
    · exact .inr ⟨_, by simpa only [q0, map_zero, zero_mul, add_zero] using a p0⟩
    obtain ⟨d, hd⟩ := o
    rcases (show p.natDegree * 2 ≠ q.natDegree * 2 + f.natDegree by omega).lt_or_gt with l | l
    · exact .inr ⟨_, fun R c m => by rw [Valuation.map_add_eq_of_lt_right _ (lt_of_pow_lt_pow_left₀ 2 zero_le (by rw [a p0 R c m, b q0 R c m]; exact pow_lt_pow_right₀ (gt R m) l)), b q0 R c m]⟩
    · exact .inr ⟨_, fun R c m => by rw [Valuation.map_add_eq_of_lt_left _ (lt_of_pow_lt_pow_left₀ 2 zero_le (by rw [a p0 R c m, b q0 R c m]; exact pow_lt_pow_right₀ (gt R m) l)), a p0 R c m]⟩
  obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 (tp.ge trivial : z ∈ _)
  rcases nf r hr with rfl | ⟨n, hn⟩
  · exact ⟨True, by simp⟩
  rcases nf s hs with rfl | ⟨m, hm⟩
  · exact ⟨True, by simp⟩
  refine ⟨n ≤ m, fun R c h => ?_⟩
  rw [← R.valuation_le_one_iff, ← pow_le_one_iff_of_nonneg zero_le two_ne_zero, map_div₀, div_pow, hn R c h, hm R c h, div_le_one₀ (pow_pos (zero_lt_one.trans (gt R h)) _), pow_le_pow_iff_right₀ (gt R h)]
theorem exists_place_pole_stable {f : k[X]} (e : y ^ 2 = aeval x f) (o : Odd f.natDegree) (tp : k⟮x, y⟯ = ⊤) (h : Transcendental k x) : ∃ V : Place k M, x ∉ V.1 ∧
    ∀ (σ : k → k) (θ : RingAut M), (∀ c, θ (algebraMap k M c) = algebraMap k M (σ c)) → θ x = x → PreservesValuationSubring₃ θ V.1 := by
  obtain ⟨V, v, m⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure k M).toSubring) (x := x) fun i => h i.isAlgebraic
  have c : ∀ a, algebraMap k M a ∈ V := fun a => v (isIntegral_algebraMap)
  refine ⟨⟨V, c, fun t => m (t ▸ trivial)⟩, m, fun σ θ a b z => ?_⟩
  obtain ⟨S, hS⟩ := unique_pole_of_odd_natDegree e o tp z
  exact (hS (V.comap (θ : M →+* M)) (by simp [a, c]) (by simpa [b])).trans (hS V c m).symm
end
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} {Q : Type} [Group Q] [TopologicalSpace Q] (T : BranchedGaloisCover X.Ω Q)
theorem exists_algHom_map_top_eq_fixedField {M : Type} [Field M] [Algebra X.Ω M] (μ : M ≃ₐ[X.Ω] fx X.Ω T.af ⊤) : ∃ i : M →ₐ[X.Ω] T.KK, (∀ z, (μ z).1 = i z) ∧ (⊤ : IntermediateField X.Ω M).map i = fx X.Ω T.af ⊤ :=
  ⟨(fx X.Ω T.af ⊤).val.comp μ.toAlgHom, fun _ => rfl, IntermediateField.ext fun z => ⟨fun ⟨w, _, h⟩ => h ▸ (μ w).2, fun h => ⟨μ.symm ⟨z, h⟩, trivial, congrArg Subtype.val (μ.apply_symm_apply _)⟩⟩⟩
theorem isAlgebraic_of_mem_coordinates [IsTopologicalGroup Q] [CompactSpace Q] (ht : Transcendental (Qb p) t) {x y : T.KK} (h : X.Ω⟮x, y⟯ = fx X.Ω T.af ⊤) (F : Subfield T.KK) (hx : x ∈ F) (hy : y ∈ F)
    (hF : ∀ a : ℚ_[p]⟮t⟯, algebraMap X.Ω T.KK a ∈ F) : Algebra.IsAlgebraic F T.KK := by
  have := isAlgebraic_adjoin_simple_of_transcendental ht
  have := tower_isGalois_fixedField_top T
  let A := algebraicClosure F T.KK
  have a1 : ∀ a, algebraMap X.Ω T.KK a ∈ A := fun a => mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]⟮t⟯) a).ringHom_of_comp_eq
    (((algebraMap X.Ω T.KK).comp (algebraMap ℚ_[p]⟮t⟯ X.Ω)).codRestrict F hF) _ (RingHom.injective _) rfl)
  have a4 : ∀ z : fx X.Ω T.af ⊤, algebraMap _ T.KK z ∈ A := fun z =>
    (show fx X.Ω T.af ⊤ ≤ A.toSubfield.toIntermediateField a1 from h.ge.trans (adjoin_le_iff.2 (Set.pair_subset (A.algebraMap_mem ⟨x, hx⟩) (A.algebraMap_mem ⟨y, hy⟩)))) z.2
  exact ⟨fun z => ((Algebra.IsAlgebraic.isAlgebraic (R := fx X.Ω T.af ⊤) z).ringHom_of_comp_eq ((algebraMap _ T.KK).codRestrict A a4) (RingHom.id _) (RingHom.injective _) rfl).restrictScalars F⟩
theorem inertia_good_place_eq_conj [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (qg : GoodReductionInertiaInner) (ht : Transcendental (Qb p) t) {g c P} (pu : IsRamifiedOnlyAtPuncture T g c P) {x : fx X.Ω T.af ⊤} {y : T.KK} {B : Finset X.Ω}
    (xP : x.1 ∉ P.1) (eo : IsUnramifiedOutside₄ x B) (o : Odd B.card) (e : y ^ 2 = ∏ b ∈ B, (x.1 - algebraMap _ _ b)) (h : X.Ω⟮x.1, y⟯ = fx X.Ω T.af ⊤) {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) (mB : ∀ b ∈ B, b ∈ V) (iB : Set.InjOn (X.ev V) B)
    {s : X.Au} (hs : s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (sV : s • V = V) {τ κ} (ov : T.LiesOverWithActionFixing s τ κ {x.1, y}) : ∃ q, κ = MulAut.conj q := by
  obtain ⟨s1, s2⟩ := mem_Fx_insert_Cs_iff.1 hs
  obtain ⟨R, gs, hR⟩ := qg _ Q T (Qb p) V _ x B (rs_ev_of_pl v) eo (fun O d m hd => by_contra fun n => (pu.2.2 O d n hd).elim fun f hf => xP ((hf _).2 (by rwa [(tower_mem_fixedField_top_iff T _).1 x.2]))) mB iB
  have tx := ov.2.2 x.1 (by simp)
  have ty := ov.2.2 y (by simp)
  refine hR s τ κ ((fx X.Ω T.af ⊤).toSubfield ⊓ (τ : T.KK →+* T.KK).eqLocusField (.id _)) ⟨ov.1, ov.2.1, by simp⟩
    (isAlgebraic_of_mem_coordinates T ht h _ ⟨x.2, tx⟩ ⟨h.le (subset_adjoin _ _ (by simp)), ty⟩ fun a => ⟨IntermediateField.algebraMap_mem _ _, (ov.1 _).trans (congrArg _ ?_)⟩) (fun z hz => hz) fun z hz => ?_
  · exact adjoin_le_iff.2 (show {t} ⊆ (fixedField (MulAction.stabilizer X.Au t) : Set X.Ω) from Set.singleton_subset_iff.2 fun m => m.2) a.2 ⟨s, s1⟩
  let f : V[X] := ∏ b ∈ B.attach, (Polynomial.X - C ⟨b, mB _ b.2⟩)
  refine openImage_hr_holds X.Ω (Qb p) V _ (rs_ev_of_pl v) _ x.1 y R (f.map V.subtype) (f.map (placeValueRingHom v)) s τ gs (by simp [f, e, Polynomial.map_prod, ← B.prod_attach]) (fun i => ?_) ?_ ov.1 (fun a ha => ?_) tx ty z (h.ge hz)
  · simp only [coeff_map]; exact ⟨(f.coeff i).2, rfl⟩
  · rintro ⟨h, hh⟩
    simp only [f, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C] at hh
    have := congrArg natDegree hh
    rw [← sq, natDegree_pow, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_attach] at this
    obtain ⟨_, _⟩ := o; omega
  · have m := (smul_valuationSubring_eq_iff₂.1 sV a).2 ha
    have := ev_smul_apply_of_fixes_c v s2 ha
    rw [← ev_eq_zero_iff_valuation_lt_one v (sub_mem m ha), place_ev_sub v m ha, ← this, sV, sub_self]
end
end ProPGrothendieck.SurfaceActionWeightCriterion
