import AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.BoundedPoles.WeightFiltration

set_option autoImplicit false

namespace AbsoluteGrothendieck.DiscClassDeformation.BoundedPoles
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {m : ℕ} {x y : LeafSeriesFractionField m CC} {a b : ℤ} {i i' : ℕ}

theorem pi_single_zero_one_apply_zero : (Pi.single 0 1 : Fin (m + 1) → ℤ) 0 = 1 := Pi.single_eq_same _ _

theorem ord_of_le₂ (hx : Ord x a i) (h : b ≤ a) : Ord x b i :=
  Ord_iff_Van.2 (weightVanishing_of_le (Ord_iff_Van.1 hx) h)
theorem ord_zero_element : Ord (0 : LeafSeriesFractionField m CC) a i := Ord_iff_Van.2 weightVanishing_zero
theorem ord_neg_of_ord (hx : Ord x a i) : Ord (-x) a i := Ord_iff_Van.2 (Van_neg (Ord_iff_Van.1 hx))
theorem ord_add_of_ord (hx : Ord x a i) (hy : Ord y a i) : Ord (x + y) a i :=
  Ord_iff_Van.2 (weightVanishing_add pi_single_zero_one_apply_zero (Ord_iff_Van.1 hx) (Ord_iff_Van.1 hy))
theorem ord_sub_of_ord (hx : Ord x a i) (hy : Ord y a i) : Ord (x - y) a i :=
  Ord_iff_Van.2 (weightVanishing_sub pi_single_zero_one_apply_zero (Ord_iff_Van.1 hx) (Ord_iff_Van.1 hy))
theorem ord_finset_sum₂ {ι : Type} (s : Finset ι) (F : ι → LeafSeriesFractionField m CC) (hF : ∀ k ∈ s, Ord (F k) a i) :
    Ord (∑ k ∈ s, F k) a i :=
  Ord_iff_Van.2 (weightVanishing_sum pi_single_zero_one_apply_zero s F fun k hk => Ord_iff_Van.1 (hF k hk))
theorem ord_mul_add (hx : Ord x a i) (hy : Ord y b i) : Ord (x * y) (a + b) i :=
  Ord_iff_Van.2 (weightVanishing_mul (Ord_iff_Van.1 hx) (Ord_iff_Van.1 hy))
theorem order_euler (w : Fin (m + 1) → ℤ) (hx : Ord x a i) : Ord (EulerDerivationFractionField w x) a i :=
  Ord_iff_Van.2 (Van_euler w (Ord_iff_Van.1 hx))

theorem Ord_of_eq {A : ℕ} {g : PS m CC} (e : x * sK m CC ^ A = ik g) (i : ℕ) : Ord x (-A) i :=
  ⟨A, g, e, fun I _ h => absurd h (by omega)⟩
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

variable {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ} {K K' : ℝ}

theorem additiveBoundedGenericRadii_radius_pos (hR : Rg β r) (j : Fin (m + 1)) : 0 < r j := (hR.gen j).1
theorem additiveBoundedGenericRadii_radius_nonneg (hR : Rg β r) (j : Fin (m + 1)) : 0 ≤ r j := (hR.gen j).1.le
theorem additiveBoundedGenericRadii_form_zero (hR : Rg β r) (j : Fin (m + 1)) : β j 0 = 0 := additiveForm_apply_zero hR.add j
theorem exists_order_of_memLocalization (hx : MemLocalizationAwayS β r x) : ∃ a : ℤ, ∀ i, Ord x a i := by
  obtain ⟨K, A, g, e, -⟩ := hx
  exact ⟨_, Ord_of_eq e⟩
theorem memLocalization_zero : MemLocalizationAwayS β r (0 : LeafSeriesFractionField m CC) := ⟨0, NLe_zero⟩
theorem memLocalization_neg (hx : MemLocalizationAwayS β r x) : MemLocalizationAwayS β r (-x) := hx.imp fun _ => NLe_neg
theorem memLocalization_ik_of_holomorphic {g : PS m CC} (hg : g ∈ HolomorphicFunctions β r) : MemLocalizationAwayS β r (ik g) := hg.imp fun _ => NLe_of_HLe
theorem memPowerMulHolomorphic_zero : MemPowerMulHolomorphic β r (0 : LeafSeriesFractionField m CC) a := ⟨0, ⟨0, HLe_zero⟩, by simp⟩
theorem memPowerMulHolomorphic_neg (hx : MemPowerMulHolomorphic β r x a) : MemPowerMulHolomorphic β r (-x) a := by
  obtain ⟨g, ⟨K, hg⟩, rfl⟩ := hx
  exact ⟨-g, ⟨K, HLe_neg hg⟩, by simp⟩
theorem HO_ik_zero_of_holomorphic {g : PS m CC} (hg : g ∈ HolomorphicFunctions β r) : MemPowerMulHolomorphic β r (ik g) 0 := ⟨g, hg, by simp⟩
theorem memLocalizedIdealPower_zero : MemLocalizedIdealPower β r (0 : LeafSeriesFractionField m CC) i := ⟨memLocalization_zero, fun _ => ord_zero_element⟩
theorem memLocalizedIdealPower_neg (hx : MemLocalizedIdealPower β r x i) : MemLocalizedIdealPower β r (-x) i := ⟨memLocalization_neg hx.1, fun a => ord_neg_of_ord (hx.2 a)⟩
theorem memPowerMulHolomorphicModIdeal_of_memPowerMulHolomorphic (hx : MemPowerMulHolomorphic β r x a) (i : ℕ) : MemPowerMulHolomorphicModIdeal β r x a i := ⟨0, memLocalizedIdealPower_zero, by simpa using hx⟩
theorem NLeT_of_NLe (hx : NLe β r x K) (i : ℕ) : NormLeModIdealPower β r i x K := ⟨0, memLocalizedIdealPower_zero, by simpa using hx⟩
theorem normLeModIdeal_of_memLocalizedIdealPower (hx : MemLocalizedIdealPower β r x i) (K : ℝ) : NormLeModIdealPower β r i x K := ⟨x, hx, by simpa using NLe_zero⟩
theorem NLeT_neg (hx : NormLeModIdealPower β r i x K) : NormLeModIdealPower β r i (-x) K := by
  obtain ⟨z, hz, hx⟩ := hx
  exact ⟨-z, memLocalizedIdealPower_neg hz, by have := NLe_neg hx; rwa [neg_sub'] at this⟩
end
end AbsoluteGrothendieck.DiscClassDeformation.BoundedPoles
