import Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Reciprocity.FontaineMazur.Local.Periods.TateCurve.Basis
import Reciprocity.FontaineMazur.Local.Periods.TateCurve.Uniformisation
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.EllipticCurves.TateCurveAddition.ParametrizationAdditive
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.EllipticCurves.TateCurve.WeierstrassGaloisPointsEquivSignTwist
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.EllipticCurves.TateCurve.WeierstrassVariableChangeGaloisSign
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.EllipticCurves.TateCurve.WeierstrassTateParameterExists

open FontaineMazurTheory.Inputs NumberField

namespace FontaineMazurTheory.Local.Periods.Tate

open scoped Classical in
theorem card_torsion (W : WeierstrassCurve ℤ) (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (n : ℕ)
    (h : W.Δ ≠ 0) (n0 : n ≠ 0) : Nat.card {P : Points W L // n • P = 0} = n ^ 2 :=
  (EllipticTateModule.L.n1 L _ n (by simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]) n0).2.2
    (Nat.cast_ne_zero.2 n0)

section
open EllipticTateModule EllipticTateModule.GoodReductionValuationRing CharactersWithLocalConditions
  AutomorphyLiftingStatement WeierstrassCurve IsLocalRing
open scoped Classical

/-- Over a field of characteristic `p`, the points fixed by `x ↦ x ^ p` are the points over `ZMod p`. -/
theorem card_fixed_pow {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (W : WeierstrassCurve (ZMod p)) :
    Nat.card {P : Pt (W.map (ZMod.castHom dvd_rfl K)) // pm _ (W.map (ZMod.castHom dvd_rfl K)) (· ^ p) P = P} =
      Nat.card W.toAffine.Point := by
  set ψ := ZMod.castHom (dvd_refl p) K
  have non {x y} : (W.map ψ).toAffine.Nonsingular (ψ x) (ψ y) ↔ W.toAffine.Nonsingular x y :=
    Affine.map_nonsingular _ ψ.injective x y
  have root {x : K} (e : x ^ p = x) : ∃ a, ψ a = x := by
    rwa [← Subfield.mem_bot_iff_pow_eq_self K p, ← ZMod.fieldRange_castHom_eq_bot p] at e
  have frob (a : ZMod p) : ψ a ^ p = ψ a := by rw [← map_pow, ZMod.pow_card]
  have fixed (Q : Pt W) : pm _ (W.map ψ) (· ^ p) (pm W (W.map ψ) ψ Q) = pm W (W.map ψ) ψ Q := by
    rcases Q with _ | ⟨x, y, h⟩
    · rfl
    · simp [pm, non.2 h, frob]
  refine (Nat.card_congr (.ofBijective (fun Q => ⟨_, fixed Q⟩)
    ⟨fun Q R e => ((L.pm _ _ W).1 ψ _ rfl).1 (congrArg Subtype.val e), ?_⟩)).symm
  rintro ⟨_ | ⟨x, y, h⟩, e⟩
  · exact ⟨0, rfl⟩
  · by_cases c : (W.map ψ).toAffine.Nonsingular (x ^ p) (y ^ p)
    · simp only [pm, c, dif_pos, Affine.Point.some.injEq] at e
      obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (root e.1) (root e.2)
      exact ⟨.some a b (non.1 h), Subtype.ext (by simp [pm, h])⟩
    · simp [pm, c] at e

/-- An integral Weierstrass equation has good reduction at every prime not dividing its discriminant. -/
theorem goodAt_of_not_dvd (W : WeierstrassCurve ℤ) {p : ℕ} (hp : p.Prime) (good : ¬(p : ℤ) ∣ W.Δ) {P : Ideal Zb}
    (max : P.IsMaximal) (mem : (p : Zb) ∈ P) : GoodAt ⊥ ((W.map (Int.castRingHom ℚ)).baseChange Qb) P
      (p + 1 - Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point) := by
  obtain ⟨O, h⟩ := exO max
  have := Fact.mk hp
  have : CharP (ResidueField O) p := (CharP.charP_iff_prime_eq_zero hp).2 (by rwa [← map_natCast (th h), th0])
  have val (n : ℤ) : O.valuation (n : Qb) ≤ 1 := by simpa using (O.valuation_le_one_iff _).2 (h n).1
  have res (n : ℤ) : rs O n = ZMod.castHom (dvd_refl p) (ResidueField O) n := by
    simpa using rs_eq_th_of_Ctr h (n : Zb)
  refine ⟨O, 1, (W.map (Int.castRingHom (ZMod p))).map (ZMod.castHom dvd_rfl _), h, by simp [VariableChange.one_def], ?_, ?_⟩
  · rw [one_smul]
    refine ⟨rd O, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    iterate 5 simpa using val _
    · rw [WeierstrassCurve.baseChange, map_Δ, map_Δ]; simpa using v1 h (b := (W.Δ : Zb)) fun c => good ((int_mem hp max mem _).1 c)
    · ext <;> simp [res]
  · rw [normOfPlaceUnder, card_bot hp max mem, T.trF, card_fixed_pow]

section
variable {ℓ : ℕ} [Fact ℓ.Prime] {M : Type} [AddCommGroup M] {b : ℕ → (Fin 2 → ℤ_[ℓ]) →+ M} (h : IsTateBasis b)
include h

theorem apply_eq_sum_single (n : ℕ) (v : Fin 2 → ℤ_[ℓ]) : b n v = ∑ i, ((v i).toZModPow n).val • b n (Pi.single i 1) := by
  simp_rw [← h.map_smul, ← map_sum]
  exact congrArg _ (by ext i; fin_cases i <;> simp)

theorem bas_single (card : ∀ n, Nat.card {x : M // ℓ ^ n • x = 0} = (ℓ ^ n) ^ 2) : Bas ℓ fun n i => b n (Pi.single i 1) where
  zero i := (h.eq_zero 0 _).2 fun j => by rw [← sub_eq_zero]; exact Subsingleton.elim (α := ZMod 1) _ _
  succ n i := h.succ n _
  span n P hP := by
    obtain ⟨v, rfl⟩ := h.exists_eq card hP
    exact ⟨fun i => ((v i).toZModPow n).val, by simpa only [natCast_zsmul] using apply_eq_sum_single h n v⟩
  free n c e i := by
    simp_rw [← map_zsmul, ← map_sum] at e
    have := (h.eq_zero n _).1 e i
    simpa [Finset.sum_apply, Pi.single_apply, ZMod.intCast_zmod_eq_zero_iff_dvd] using this

theorem mx_single {f : M → M} {A : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]} (hA : ∀ n v, f (b n v) = b n (A.mulVec v)) :
    Mx ℓ (fun n i => b n (Pi.single i 1)) f A := fun n j => by
  rw [hA, apply_eq_sum_single h]; simp
end
end

open EllipticTateModule CharactersWithLocalConditions AutomorphyLiftingStatement in
theorem goodReduction_closure : GoodReduction (AlgebraicClosure ℚ) := by
  intro W ℓ _ b hb σ A hA p hp ne good 𝔓 max mem
  have Δ0 : W.Δ ≠ 0 := fun e => good (e ▸ dvd_zero _)
  have hE : IsEllipticCurveOver ⊥ ((W.map (Int.castRingHom ℚ)).baseChange Qb) :=
    ⟨inferInstance, by simp, by simp, by simp, by simp, by simp, by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_Δ]; simpa⟩
  have all (g : G) : g ∈ Gal ⊥ := by simp [Gal]
  have same (g : G) : act _ g = mapPoints W (g : Qb →+* Qb) := by
    ext (_ | ⟨x, y, h⟩)
    · rfl
    · exact dif_pos _
  have B := bas_single hb fun n => card_torsion W _ _ Δ0 (NeZero.ne _)
  obtain ⟨e, ρ, B₀, M₀⟩ := ((L.existenceProperty ⊥ _ hE).2.2.2.2 ℓ).1
  obtain ⟨X, hX⟩ := ((ta ℓ _).2 _ B₀).2.2.2.2.1 _ B
  have tate : Tate ⊥ _ _ fun g => X * ρ g * X⁻¹ := ⟨B, fun g hg => by
    rw [same]; exact hX _ _ (same g ▸ M₀ g hg)⟩
  have e : (X * ρ σ * X⁻¹).val = A := (((ta ℓ _).2 _ B).1 _).unique (same σ ▸ tate.2 σ (all σ)) (mx_single hb hA)
  have hℓ : (ℓ : Zb) ∉ 𝔓 := fun h => ne ((Nat.prime_dvd_prime_iff_eq hp Fact.out).1
    (Int.natCast_dvd_natCast.1 ((int_mem hp max mem ℓ).1 (by simpa))))
  obtain ⟨one, frob⟩ := L.tateModuleGoodReduction₂ ℓ ⊥ _ _ _ 𝔓 _ hE tate max (goodAt_of_not_dvd W hp good max mem) hℓ
  rw [← e]
  refine ⟨fun h => congrArg Units.val (one σ ⟨h, all σ⟩), fun h => ?_⟩
  have card := card_bot hp max mem
  obtain ⟨trace, det, -⟩ := frob σ ⟨all σ, by rwa [card]⟩
  exact ⟨trace.trans (by push_cast; rfl), det.trans (congrArg _ card)⟩

open scoped Classical in
instance ellipticCurves : EllipticCurves where
  card_torsion := card_torsion
  goodReduction := goodReduction_closure
  uniformisation W q _ Δ0 bad mult split := by
    obtain ⟨a, a0, a1, j, -⟩ := W.exists_tateParameter_of_prime_dvd_discr q Δ0 bad mult
    obtain ⟨_, -, s, -, C, hC, sign⟩ :=
      W.exists_variableChange_tateCurve_algebraicClosure_galois_signBehavior q Δ0 bad mult a a0 a1 j
    obtain ⟨θ, hθ⟩ := W.exists_addEquiv_point_tateCurve_signTwist_of_variableChange_galois_signBehavior q a s C hC sign
    have adds : AddsOnAnnulus (algebraMap _ ℂ_[q] a) := fun _ _ =>
      TateCurve.point_mul_eq_add_of_norm_le_one ((map_ne_zero _).2 a0) (by rwa [nnnorm_algebraMap'])
    exact ⟨a, adds.uniformisation a0 a1 θ fun g =>
      (hθ g).1 (by_contra fun ne => map_ne_neg a1 split hC g ((sign g).2 ne))⟩

end FontaineMazurTheory.Local.Periods.Tate
