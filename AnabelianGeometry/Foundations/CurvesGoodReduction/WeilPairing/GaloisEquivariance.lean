import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties

universe u

namespace PadicSections
namespace V

open B

section Val

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem place_valuation_nonzero_const (V : HPlace k F) {c : k} (hc : c ≠ 0) :
    V.1.valuation (algebraMap k F c) = 1 := by
  have h1 : V.1.valuation (algebraMap k F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 : V.1.valuation (algebraMap k F c⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have hne : V.1.valuation (algebraMap k F c) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero (algebraMap k F)).2 hc)
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 hne)).1 h2)

theorem valueAtPlace_unique {V : HPlace k F} {f : F} {c c' : k} (h : IsValueAtPlace V f c)
    (h' : IsValueAtPlace V f c') : c = c' := by
  by_contra hne
  have h1 := place_valuation_nonzero_const V (sub_ne_zero.2 hne)
  have e : algebraMap k F (c - c') = (f - algebraMap k F c') - (f - algebraMap k F c) := by
    rw [map_sub]; ring
  rw [e] at h1
  have h2 := Valuation.map_sub_lt V.1.valuation h' h
  rw [h1] at h2
  exact lt_irrefl _ h2

theorem valuation_eq_one_of_value_ne_zero₆ {V : HPlace k F} {f : F} {c : k} (h : IsValueAtPlace V f c) (hc : c ≠ 0) :
    V.1.valuation f = 1 := by
  have h2 : V.1.valuation (f - algebraMap k F c) < V.1.valuation (algebraMap k F c) := by
    rw [place_valuation_nonzero_const V hc]; exact h
  rw [Valuation.map_eq_of_sub_lt V.1.valuation h2, place_valuation_nonzero_const V hc]

theorem exists_value_of_deg_eq_one (V : HPlace k F) (hdeg : V.deg = 1) {f : F}
    (hf : V.1.valuation f ≤ 1) : ∃ c : k, IsValueAtPlace V f c := by
  unfold HPlace.deg at hdeg
  have h1 : (1 : F) ∈ V.ring := V.1.one_mem
  have hfR : f ∈ V.ring := (V.1.valuation_le_one_iff f).1 hf
  let x1 : V.ring ⧸ (V.max).comap V.ring.subtype := Submodule.Quotient.mk ⟨1, h1⟩
  have hx1 : x1 ≠ 0 := by
    intro h
    rw [Submodule.Quotient.mk_eq_zero] at h
    have h3 : V.1.valuation (1 : F) < 1 := h
    simp at h3
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' x1 hx1).1 hdeg
    (Submodule.Quotient.mk ⟨f, hfR⟩)
  refine ⟨c, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hc
  have h2 : V.1.valuation (c • (1 : F) - f) < 1 := hc
  unfold IsValueAtPlace
  rw [Algebra.algebraMap_eq_smul_one, ← Valuation.map_neg, neg_sub]
  exact h2

end Val


section Ev

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

open Classical in
noncomputable def UnitValueAtPlace (V : HPlace k F) (f : F) : k :=
  if h : ∃ c : k, IsValueAtPlace V f c ∧ c ≠ 0 then Classical.choose h else 1

theorem unitValueAtPlace_ne_zero (V : HPlace k F) (f : F) : UnitValueAtPlace V f ≠ 0 := by
  unfold UnitValueAtPlace
  split_ifs with h
  · exact (Classical.choose_spec h).2
  · exact one_ne_zero

theorem unitValueAtPlace_eq_of_value {V : HPlace k F} {f : F} {c : k} (h : IsValueAtPlace V f c) (hc : c ≠ 0) :
    UnitValueAtPlace V f = c := by
  have hex : ∃ c : k, IsValueAtPlace V f c ∧ c ≠ 0 := ⟨c, h, hc⟩
  unfold UnitValueAtPlace
  rw [dif_pos hex]
  exact valueAtPlace_unique (Classical.choose_spec hex).1 h

theorem isValue_unitValueAtPlace (V : HPlace k F) (hdeg : V.deg = 1) {f : F} (hv : V.1.valuation f = 1) :
    IsValueAtPlace V f (UnitValueAtPlace V f) := by
  obtain ⟨c, hc⟩ := exists_value_of_deg_eq_one V hdeg hv.le
  have hc0 : c ≠ 0 := by
    rintro rfl
    unfold IsValueAtPlace at hc
    simp [hv] at hc
  rw [unitValueAtPlace_eq_of_value hc hc0]
  exact hc

noncomputable def ValueProdOnDivisor (f : F) (X : HDiv k F) : k := X.prod fun V n => UnitValueAtPlace V f ^ n

theorem valueProdOnDivisor_zero (f : F) : ValueProdOnDivisor f (0 : HDiv k F) = 1 := by
  unfold ValueProdOnDivisor; exact Finsupp.prod_zero_index

theorem valueProdOnDivisor_add (f : F) (X Y : HDiv k F) : ValueProdOnDivisor f (X + Y) = ValueProdOnDivisor f X * ValueProdOnDivisor f Y := by
  unfold ValueProdOnDivisor
  exact Finsupp.prod_add_index' (fun _ => zpow_zero _) (fun V _ _ => zpow_add₀ (unitValueAtPlace_ne_zero V f) _ _)

theorem valueProdOnDivisor_ne_zero (f : F) (X : HDiv k F) : ValueProdOnDivisor f X ≠ 0 := by
  unfold ValueProdOnDivisor Finsupp.prod
  exact Finset.prod_ne_zero_iff.2 fun V _ => zpow_ne_zero _ (unitValueAtPlace_ne_zero V f)

theorem valueProdOnDivisor_neg (f : F) (X : HDiv k F) : ValueProdOnDivisor f (-X) = (ValueProdOnDivisor f X)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← valueProdOnDivisor_add, neg_add_cancel, valueProdOnDivisor_zero]

theorem valueProdOnDivisor_sub (f : F) (X Y : HDiv k F) : ValueProdOnDivisor f (X - Y) = ValueProdOnDivisor f X / ValueProdOnDivisor f Y := by
  rw [sub_eq_add_neg, valueProdOnDivisor_add, valueProdOnDivisor_neg, div_eq_mul_inv]

theorem valueProdOnDivisor_nsmul (f : F) (X : HDiv k F) (n : ℕ) : ValueProdOnDivisor f (n • X) = ValueProdOnDivisor f X ^ n := by
  induction n with
  | zero => rw [zero_smul, valueProdOnDivisor_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, valueProdOnDivisor_add, ih, pow_succ]

theorem evalOnDivisor_valueProdOnDivisor {f : F} {X : HDiv k F} (hdeg : ∀ V : HPlace k F, V.deg = 1)
    (hX : ∀ V ∈ X.support, V.1.valuation f = 1) : IsValueOnDivisor f X (ValueProdOnDivisor f X) :=
  ⟨fun V => UnitValueAtPlace V f, fun V hV => ⟨isValue_unitValueAtPlace V (hdeg V) (hX V hV), unitValueAtPlace_ne_zero V f⟩, rfl⟩

theorem eq_valueProdOnDivisor_of_evalOnDivisor {f : F} {X : HDiv k F} {z : k} (h : IsValueOnDivisor f X z) : z = ValueProdOnDivisor f X := by
  obtain ⟨c, hc, rfl⟩ := h
  unfold ValueProdOnDivisor
  apply Finsupp.prod_congr
  intro V hV
  rw [unitValueAtPlace_eq_of_value (hc V hV).1 (hc V hV).2]

end Ev


section Div

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem isDivOf_mul_add₄ {f g : F} {X Y : HDiv k F} (hf : IsDivOf k F f X) (hg : IsDivOf k F g Y) :
    IsDivOf k F (f * g) (X + Y) := fun V t ht => by
  rw [map_mul, hf V t ht, hg V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]

theorem isDivOf_inv_neg₂ {f : F} {X : HDiv k F} (hf : IsDivOf k F f X) : IsDivOf k F f⁻¹ (-X) :=
  fun V t ht => by rw [map_inv₀, hf V t ht, Finsupp.neg_apply, zpow_neg]

theorem isDivOf_div_sub₄ {f g : F} {X Y : HDiv k F} (hf : IsDivOf k F f X) (hg : IsDivOf k F g Y) :
    IsDivOf k F (f / g) (X - Y) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]; exact isDivOf_mul_add₄ hf (isDivOf_inv_neg₂ hg)

theorem isDivOf_pow_nsmul₁₂ {f : F} {X : HDiv k F} (hf : IsDivOf k F f X) (n : ℕ) :
    IsDivOf k F (f ^ n) (n • X) := by
  induction n with
  | zero => intro V t ht; simp
  | succ n ih => rw [pow_succ, succ_nsmul]; exact isDivOf_mul_add₄ ih hf

theorem isDivOf_push₆ (s : ConstantPreservingAut₃ k F) {f : F} {X : HDiv k F} (hf : IsDivOf k F f X) :
    IsDivOf k F (s.σ f) (HDiv.push s X) := fun W t ht => by
  obtain ⟨V, rfl⟩ : ∃ V, HPlace.push s V = W := ⟨_, HPlace.push_inv s W⟩
  rw [HDiv.push_apply, ← map_zpow₀, HPlace.push_eq_iff, map_zpow₀, map_zpow₀,
    RingEquiv.symm_apply_apply]
  exact hf V _ (IsUnif.of_push s V ht)

theorem valuation_eq_one_of_isDivOf_apply_zero (hunif : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) {f : F} {X : HDiv k F}
    (hf : IsDivOf k F f X) {V : HPlace k F} (hV : X V = 0) : V.1.valuation f = 1 := by
  obtain ⟨t, ht⟩ := hunif V
  rw [hf V t ht, hV, zpow_zero]

theorem isValue_push_of_constantsAut (s : ConstantPreservingAut₃ k F) (τ : k ≃+* k) (hτ : ActsOnConstantsBy s τ) {V : HPlace k F}
    {f : F} {c : k} (h : IsValueAtPlace V f c) : IsValueAtPlace (HPlace.push s V) (s.σ f) (τ c) := by
  unfold IsValueAtPlace at *
  rw [← hτ c, ← map_sub]
  have h2 := (HPlace.push_lt_iff s V (s.σ (f - algebraMap k F c)) 1).2 (by simpa using h)
  simpa using h2

theorem unitValueAtPlace_push (s : ConstantPreservingAut₃ k F) (τ : k ≃+* k) (hτ : ActsOnConstantsBy s τ) {V : HPlace k F}
    {f : F} {c : k} (h : IsValueAtPlace V f c) (hc : c ≠ 0) :
    UnitValueAtPlace (HPlace.push s V) (s.σ f) = τ (UnitValueAtPlace V f) := by
  rw [unitValueAtPlace_eq_of_value h hc, unitValueAtPlace_eq_of_value (isValue_push_of_constantsAut s τ hτ h) ((map_ne_zero τ).2 hc)]

theorem isValue_div {V : HPlace k F} {f g : F} {a b : k} (ha : IsValueAtPlace V f a)
    (hb : IsValueAtPlace V g b) (hb0 : b ≠ 0) : IsValueAtPlace V (f / g) (a / b) := by
  unfold IsValueAtPlace at *
  have hg1 := valuation_eq_one_of_value_ne_zero₆ hb hb0
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg1
  have hB0 : algebraMap k F b ≠ 0 := (map_ne_zero (algebraMap k F)).2 hb0
  have e : f / g - algebraMap k F (a / b) = ((f - algebraMap k F a) * algebraMap k F b -
      algebraMap k F a * (g - algebraMap k F b)) * (g⁻¹ * (algebraMap k F b)⁻¹) := by
    rw [map_div₀]; field_simp; ring
  rw [e, map_mul, map_mul, map_inv₀, map_inv₀, hg1, place_valuation_nonzero_const V hb0, inv_one, mul_one, mul_one]
  apply Valuation.map_sub_lt
  · rw [map_mul, place_valuation_nonzero_const V hb0, mul_one]; exact ha
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 a))) hb

theorem valueProdOnDivisor_push (s : ConstantPreservingAut₃ k F) (f : F) (X : HDiv k F) :
    ValueProdOnDivisor f (HDiv.push s X) = X.prod fun V n => UnitValueAtPlace (HPlace.push s V) f ^ n := by
  unfold ValueProdOnDivisor HDiv.push
  rw [Finsupp.mapDomain.addMonoidHom_apply]
  exact Finsupp.prod_mapDomain_index (fun _ => zpow_zero _)
    (fun V _ _ => zpow_add₀ (unitValueAtPlace_ne_zero V f) _ _)

theorem map_valueProdOnDivisor (τ : k ≃+* k) (f : F) (X : HDiv k F) :
    τ (ValueProdOnDivisor f X) = X.prod fun V n => τ (UnitValueAtPlace V f) ^ n := by
  unfold ValueProdOnDivisor
  rw [map_finsuppProd]
  simp only [map_zpow₀]

end Div


end V
end PadicSections
