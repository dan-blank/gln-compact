import AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.FixedField
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.InducedAutomorphism
import AnabelianGeometry.Foundations.Curves.RegularFunctions.Constant
/-! Parts b and c: orders off `S` are divisible, places above `S` are finitely many. -/
noncomputable section
open PadicSections PadicSections.G PadicSections.B HE Polynomial
namespace PadicSections.G.FrobeniusEigenvalueBound

theorem val_lt_one_iff {F E : Type} [Field F] [Field E] [Algebra F E] {O : ValuationSubring E} {V : ValuationSubring F} (h : O.comap (algebraMap F E) = V) (a : F) :
    O.valuation (algebraMap F E a) < 1 ↔ V.valuation a < 1 := by
  subst h
  by_cases a0 : a = 0
  · simp [a0]
  have e : ∀ {G : Type} [Field G] (W : ValuationSubring G) {b : G}, b ≠ 0 → (W.valuation b < 1 ↔ b⁻¹ ∉ W) := fun W b b0 => by
    rw [← W.valuation_le_one_iff, map_inv₀, not_le, one_lt_inv₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 b0))]
  rw [e _ a0, e _ ((_root_.map_ne_zero _).2 a0), ValuationSubring.mem_comap, map_inv₀]

/-- On a place of degree one every unit is a constant times a 1-unit. -/
theorem exists_const_near {k F : Type} [Field k] [Field F] [Algebra k F] (V : HPlace k F) (hV : V.deg = 1) {w : F} (hw : V.1.valuation w = 1) :
    ∃ c : k, c ≠ 0 ∧ V.1.valuation (w / algebraMap k F c - 1) < 1 := by
  let I := (V.max).comap V.ring.subtype
  have m1 : (1 : F) ∈ V.ring := V.1.one_mem
  have mw : w ∈ V.ring := (V.1.valuation_le_one_iff w).1 hw.le
  have n1 : (Submodule.Quotient.mk ⟨1, m1⟩ : V.ring ⧸ I) ≠ 0 := fun h => by
    have : V.1.valuation (1 : F) < 1 := (Submodule.Quotient.mk_eq_zero I).1 h
    simp at this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ n1).1 hV (Submodule.Quotient.mk ⟨w, mw⟩)
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hc
  replace hc : V.1.valuation (c • (1 : F) - w) < 1 := hc
  rw [Algebra.smul_def, mul_one] at hc
  have vc : V.1.valuation (algebraMap k F c) = 1 := by
    have h := V.1.valuation.map_add_eq_of_lt_right (x := algebraMap k F c - w) (y := w) (hc.trans_eq hw.symm)
    rwa [sub_add_cancel, hw] at h
  have c0 : algebraMap k F c ≠ 0 := fun h => by simp [h] at vc
  refine ⟨c, fun h => c0 (by rw [h, map_zero]), ?_⟩
  rw [div_sub_one c0, map_div₀, vc, div_one, Valuation.map_sub_swap]; exact hc

section
variable {K : Type} [Field K] {ℓ : ℕ} {L : Subfield (Cl K)} (hKL : ∀ a : K, algebraMap K (Cl K) a ∈ L)

/-- `g` lies in the inertia group of a place of `Cl K` that lies over no place of `S`. -/
def IsInertOff (S : Set (ValuationSubring K)) (g : GK K) : Prop :=
  ∃ O : ValuationSubring (Cl K), O ≠ ⊤ ∧ O.comap (algebraMap K (Cl K)) ∉ S ∧ ∀ y ∈ O, O.valuation (g y - y) < 1

/-- The place of `K` under a place of `L`. -/
def below (V : ValuationSubring L) : ValuationSubring K := V.comap ((algebraMap K (Cl K)).codRestrict L hKL)

/-- c. Only finitely many places of `L` lie above a finite set of places of `K`. -/
theorem finite_places_above [Algebra (ClosureConstantField (K := K) ℓ) L] [IsAlgClosed (ClosureConstantField (K := K) ℓ)]
    {S : Set (ValuationSubring K)} (sf : S.Finite) (hF : IsFunField (ClosureConstantField (K := K) ℓ) L) :
    {V : HPlace (ClosureConstantField (K := K) ℓ) L | below hKL V.1 ∈ S}.Finite := by
  obtain ⟨-, hu, hdiv, -⟩ := PadicSections.V.CBaseT_base _ _ hF
  refine (sf.biUnion (t := fun v => {V : HPlace (ClosureConstantField (K := K) ℓ) L | below hKL V.1 = v}) fun v _ => ?_).subset fun V hV => Set.mem_biUnion hV rfl
  by_cases hv : v = ⊤
  · refine Set.finite_empty.subset fun V hV => V.2.2 (eq_top_iff.2 fun y _ => ?_)
    have int : IsIntegral K (y : Cl K) := Algebra.IsIntegral.isIntegral _
    have h1 : ∀ a : K, (⟨algebraMap K (Cl K) a, hKL a⟩ : L) ∈ V.1 := fun a => by
      have : a ∈ below hKL V.1 := by rw [show below hKL V.1 = v from hV, hv]; exact ValuationSubring.mem_top a
      exact this
    have int' : IsIntegral V.1 y := by
      obtain ⟨Q, hQ, hy⟩ := int
      refine ⟨Q.map (((algebraMap K (Cl K)).codRestrict L hKL).codRestrict V.1.toSubring h1), hQ.map _, L.subtype.injective ?_⟩
      rw [eval₂_map, hom_eval₂, map_zero]; exact hy
    obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 int'
    exact z.2
  · obtain ⟨a, ha⟩ : ∃ a, a ∉ v := by by_contra h; push Not at h; exact hv (eq_top_iff.2 fun x _ => h x)
    have f0 : (⟨algebraMap K (Cl K) a, hKL a⟩ : L) ≠ 0 := fun h => ha (by
      rw [(map_eq_zero (algebraMap K (Cl K))).1 (congrArg Subtype.val h)]; exact v.zero_mem)
    obtain ⟨D, hD⟩ := hdiv _ f0
    refine D.support.finite_toSet.subset fun V hV => Finsupp.mem_support_iff.2 fun h => ha ?_
    obtain ⟨t, ht⟩ := hu V
    have h1 := hD V t ht
    rw [h, zpow_zero] at h1
    rw [← show below hKL V.1 = v from hV]
    exact (V.1.valuation_le_one_iff _).1 h1.le

/-- b. If inertia off `S` fixes an `N`-th root of `f`, then `N` divides the order of `f` at every place not above `S`. `tame`: the conclusion
of gln's `exists_tame_inertia_element_over_place` at `V`. -/
theorem dvd_of_inertia_fixed [Algebra (ClosureConstantField (K := K) ℓ) L] [IsAlgClosed (ClosureConstantField (K := K) ℓ)]
    (halg : ∀ a, ((algebraMap (ClosureConstantField (K := K) ℓ) L a : L) : Cl K) = a) {S : Set (ValuationSubring K)}
    (hF : IsFunField (ClosureConstantField (K := K) ℓ) L) {N : ℕ} (hN : 0 < N) {x : Cl K} {f : L} (hx : x ^ N = f) (f0 : f ≠ 0)
    (fix : ∀ g ∈ GeometricGroupOfSubfield L, IsInertOff S g → g x = x) {V : HPlace (ClosureConstantField (K := K) ℓ) L} {t : L} (ht : IsUnif V t)
    (tame : ∀ y : Cl K, y ^ N = t → ∃ (O : ValuationSubring (Cl K)) (g : GK K) (ζ : ClosureConstantField (K := K) ℓ),
      O.comap (algebraMap L (Cl K)) = V.1 ∧ O ≠ ⊤ ∧ g ∈ GeometricGroupOfSubfield L ∧ InertAt g O ∧ IsPrimitiveRoot ζ N ∧ g y = (ζ : Cl K) * y ∧
      ∀ (r : Cl K) (u : L), r ^ N = algebraMap L (Cl K) u → O.valuation (algebraMap L (Cl K) u - 1) < 1 → g r = r)
    (hV : below hKL V.1 ∉ S) {D : HDiv (ClosureConstantField (K := K) ℓ) L} (hD : IsDivOf _ L f D) : (N : ℤ) ∣ D V := by
  have t0 : t ≠ 0 := fun h => Voc_unif_ne_zero V ht (by rw [h, map_zero])
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (t : Cl K) hN
  have y0 : y ≠ 0 := fun h => t0 (Subtype.ext (by rw [← hy, h, zero_pow hN.ne']; rfl))
  obtain ⟨O, g, ζ, hO, hOt, hg, hi, hζ, hgy, hr⟩ := tame y hy
  obtain ⟨-, -, -, -, -, hdeg, -⟩ := PadicSections.V.CBaseT_base _ _ hF
  obtain ⟨c, c0, hc⟩ := exists_const_near V (hdeg V) (w := f / t ^ D V) (by rw [map_div₀, map_zpow₀, hD V t ht, div_self (zpow_ne_zero _ (Voc_unif_ne_zero V ht))])
  obtain ⟨e, he⟩ := IsAlgClosed.exists_pow_nat_eq c hN
  have e0 : (e : Cl K) ≠ 0 := fun h => c0 (by rw [← he, show e = 0 from Subtype.ext h, zero_pow hN.ne'])
  have x0 : x ≠ 0 := fun h => f0 (Subtype.ext (by rw [← hx, h, zero_pow hN.ne']; rfl))
  have h1 := hr (x / y ^ D V / e) (f / t ^ D V / algebraMap _ L c) (by
    rw [div_pow, div_pow, hx, ← zpow_natCast (y ^ D V), zpow_comm, zpow_natCast, hy, map_div₀, map_div₀, map_zpow₀]
    congr 1
    exact (congrArg Subtype.val he).trans (halg c).symm) (by rw [← map_one (algebraMap L (Cl K)), ← map_sub]; exact (val_lt_one_iff hO _).2 hc)
  have gx : g x = x := fix g hg ⟨O, hOt, by rw [show O.comap (algebraMap K (Cl K)) = below hKL V.1 by rw [← hO]; rfl]; exact hV, hi.2⟩
  have ge : g e = e := by rw [← halg e]; exact hg _ (SetLike.coe_mem _)
  rw [map_div₀, map_div₀, gx, ge, map_zpow₀, hgy, mul_zpow, div_left_inj' e0, div_eq_mul_inv, div_eq_mul_inv] at h1
  replace h1 := (mul_eq_right₀ (zpow_ne_zero _ y0)).1 (inv_injective (mul_left_cancel₀ x0 h1))
  exact (hζ.zpow_eq_one_iff_dvd _).1 (Subtype.ext ((map_zpow₀ (ClosureConstantField (K := K) ℓ).subtype ζ (D V)).trans h1))
end
end PadicSections.G.FrobeniusEigenvalueBound
