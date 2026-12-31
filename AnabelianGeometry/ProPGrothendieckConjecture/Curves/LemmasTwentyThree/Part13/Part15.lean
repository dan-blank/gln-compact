import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part20

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {x y : F} {W V V' : ValuationSubring F}
variable (v D L x W) in
def hasExpansionAtSpecialFibrePoint : Prop := ∃ (A : Subring F) (s : A) (φ : A →+* PowerSeries (Qb p)), (A : Set F) = ModelLocalRing L x W ∧ IsParameterAt L W s ∧ φ s = PowerSeries.X ∧
  (∀ a : A, (∀ c, a.1 = algebraMap _ _ c → φ a = PowerSeries.C c) ∧ IsGreatest (Set.range fun n => ‖PowerSeries.coeff n (φ a)‖) (v a) ∧ FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range fun n => PowerSeries.coeff n (φ a))) ∧
    ∃ a' : A, a' * D s = D a ∧ φ a' = PowerSeries.derivative (R := _) (φ a)) ∧ (∀ c : Qb p, ‖c‖ < 1 → ∃ V, PlaceLiesInResidueDisc L x W V ∧ V.valuation (s - algebraMap _ _ c) < 1) ∧
  ∀ V (c : Qb p), PlaceLiesInResidueDisc L x W V → V.valuation (s - algebraMap _ _ c) < 1 → IsParameterAt L V (s - algebraMap _ _ c) ∧ ∀ a : A, ∃ b, HasSum (fun n => PowerSeries.coeff n (φ a) * c ^ n) b ∧ V.valuation (a - algebraMap _ _ b) < 1 ∧
    (a.1 - algebraMap _ _ b) / (s.1 - algebraMap _ _ c) ∈ A
theorem d0_sz {A : Subring F} (hA : (A : Set F) = ModelLocalRing L x W) (V) : CurveTowers.T.L.PlaceLiesInLocalDisc p ⟨W, A⟩ V ↔ PlaceLiesInResidueDisc L x W V :=
  ⟨fun h => ⟨h.1, fun a m => h.2 a (hA.ge m)⟩, fun h => ⟨h.1, fun a m => h.2 a (hA.le m)⟩⟩
theorem exists_discRing_eq_localRing (H : dsW v D L y W) (e : (chartLocalRing L y W : Set F) = ModelLocalRing L x W) (h : hasExpansionAtSpecialFibrePoint v D L x W) : ∃ (A : Subring F) (s : F), (A : Set F) = ModelLocalRing L x W ∧ IsDiscParameter₂ v D L ⟨W, A⟩ s := by
  obtain ⟨A, s, φ, hA, un, f1, f2, f3, f4⟩ := h
  have mA : ∀ {a}, a ∈ A ↔ a ∈ chartLocalRing L y W := fun {a} => by rw [← SetLike.mem_coe, hA, ← e]; rfl
  have sz := d0_sz (p := p) hA
  have hs : s.1 ∈ chartLocalRing L y W := mA.1 s.2
  have reg : ∀ q ∈ chartLocalRing L y W, v q = 1 → ∀ a, (∀ V, PlaceLiesInResidueDisc L x W V → a ∈ V) → q * a ∈ chartLocalRing L y W → a ∈ chartLocalRing L y W := fun q hq q1 =>
    H.fac hs un (fun q => ∀ a, (∀ V, PlaceLiesInResidueDisc L x W V → a ∈ V) → q * a ∈ chartLocalRing L y W → a ∈ chartLocalRing L y W)
      (fun q hq u a _ m => by simpa [ne_zero_of_valuation_eq_one₂ u] using mul_mem (inv_mem_chartLocalRing hq u) m)
      (fun q hq c c1 ih a ha m => by
        obtain ⟨V, z, hc⟩ := f3 c c1
        obtain ⟨b, -, k1, k2⟩ := (f4 V c z hc).2 ⟨_, mA.2 m⟩
        replace k1 : V.valuation ((s.1 - algebraMap _ F c) * q * a - algebraMap _ F b) < 1 := k1
        replace k2 : ((s.1 - algebraMap _ F c) * q * a - algebraMap _ F b) / (s.1 - algebraMap _ F c) ∈ A := k2
        have qV : q ∈ V := let ⟨_, o, _⟩ := z.2 q (e.le hq); mem_of_valuation_sub_algebraMap_lt_one z.1 o
        have n0 : s.1 - algebraMap _ F c ≠ 0 := fun o => by simpa [o] using H.un1 (H.unc un c1)
        obtain rfl : b = 0 := value_unique_of_Pl z.1 k1 (by rw [map_zero, sub_zero, mul_assoc]; exact valuation_mul_lt_one_of_lt_one_of_mem hc (mul_mem qV (ha V z)))
        refine ih a ha (mA.1 ?_)
        rwa [map_zero, sub_zero, mul_assoc, mul_div_cancel_left₀ _ n0] at k2) hq q1
  refine ⟨A, s, hA, H.pt, un, fun a => ⟨fun m => ⟨mem_field_of_mem_chartLocalRing (mA.1 m), H.v1 (mA.1 m), fun V z => let ⟨_, o, _⟩ := z.2 a m; mem_of_valuation_sub_algebraMap_lt_one z.1 o⟩, fun ⟨m, a1, h⟩ => ?_⟩, fun a m => H.mem_valuationSubring_of_mem_localRing (mA.1 m),
    fun a m => ⟨?_, fun w => (H.nor a m w).imp fun b o => ⟨mA.2 o.1, o.2⟩⟩, s.2, φ, f1, f2, fun c c1 => (f3 c c1).imp fun V o => ⟨(sz V).2 o.1, o.2⟩, fun V c z => f4 V c ((sz V).1 z)⟩
  · obtain ⟨q, dq, hq⟩ := H.den m a1
    exact mA.2 (reg q (H.mem_chartLocalRing_of_mem_polynomialRing (mem_integralPolynomialRing_of_isNormOneDenominator dq)) (H.vD dq) a (fun V z => h V ((sz V).2 z)) (mem_chartLocalRing_of_mem_dsB hq))
  · by_cases a1 : v a ≤ 1
    · obtain ⟨q, dq, hq⟩ := H.den m a1
      exact ⟨q, mA.2 (H.mem_chartLocalRing_of_mem_polynomialRing (mem_integralPolynomialRing_of_isNormOneDenominator dq)), fun o => by simpa [o] using H.vD dq, mA.2 (mul_comm q a ▸ mem_chartLocalRing_of_mem_dsB hq)⟩
    · have a0 : a ≠ 0 := fun o => a1 (by simp [o])
      obtain ⟨q, dq, hq⟩ := H.den (inv_mem m) (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ (not_le.1 a1).le)
      exact ⟨_, mA.2 (mem_chartLocalRing_of_mem_dsB hq), mul_ne_zero (fun o => by simpa [o] using H.vD dq) (inv_ne_zero a0), mA.2 (by rw [mul_left_comm, mul_inv_cancel₀ a0, mul_one]; exact H.mem_chartLocalRing_of_mem_polynomialRing (mem_integralPolynomialRing_of_isNormOneDenominator dq))⟩
end ProPGrothendieck.CurveTowers.W
