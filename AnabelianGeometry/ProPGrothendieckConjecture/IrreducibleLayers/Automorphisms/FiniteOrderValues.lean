import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Automorphisms.LayerScalar
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.CharacterExtension.CyclotomicIntegers
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Lemmas.Part05

noncomputable section
namespace ProPGrothendieck.IR
open Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime]
theorem sum_characters_orthogonality {A : Type} [CommGroup A] [Finite A] : ∃ _ : Fintype (A →* ℂ_[p]ˣ), ∀ a, (a = 1 → ∑ j : A →* ℂ_[p]ˣ, (j a).1 = Nat.card A) ∧ (a ≠ 1 → ∑ j : A →* ℂ_[p]ˣ, (j a).1 = 0) := by
  have : NeZero (Monoid.exponent A : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  have c := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A ℂ_[p]
  have := Nat.finite_of_card_ne_zero (c ▸ Nat.card_pos.ne')
  let := Fintype.ofFinite (A →* ℂ_[p]ˣ)
  refine ⟨this, fun a => ⟨fun e => by simp [e, ← c], fun n => sum_hom_units_eq_zero (G := A →* ℂ_[p]ˣ) ⟨⟨fun j => (j a).1, rfl⟩, fun _ _ => rfl⟩ fun z => ?_⟩⟩
  obtain ⟨j, m⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity A ℂ_[p] n
  exact m (Units.ext (DFunLike.congr_fun z j))
theorem exists_elem_of_character_values_finite_order (hg : TorsionUnitsOfGroupRing) (hp : p ≠ 2) {A : Type} [CommGroup A] [Fintype A] (a : IsPGroup p A) (f : A → ℤ_[p]) (n : ℕ) (h : ∀ j : A →* ℂ_[p]ˣ, (∑ ω, j ω * zC p (f ω)) ^ p ^ n = 1) :
    ∃ b, ∀ j : A →* ℂ_[p]ˣ, ∑ ω, j ω * zC p (f ω) = j b := by
  classical
  obtain ⟨_, o⟩ := sum_characters_orthogonality (p := p) (A := A)
  let L (j : A →* ℂ_[p]ˣ) := MonoidAlgebra.liftNCRingHom (zC p) ((Units.coeHom _).comp j) fun _ _ => .all _ _
  have l : ∀ j, L j (∑ ω, .single ω (f ω)) = ∑ ω, j ω * zC p (f ω) := fun j => by simp [L, mul_comm]
  have k : ∀ b u, ∑ j, j b⁻¹ * L j u = Nat.card A * zC p (u.coeff b) := fun b u => by
    induction u using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u v s t => simp only [map_add, mul_add, Finset.sum_add_distrib, s, t, MonoidAlgebra.coeff_add, Finsupp.add_apply]
    | single ω r =>
      have : ∀ j, j b⁻¹ * L j (.single ω r) = j (b⁻¹ * ω) * zC p r := fun j => by simp [L]; ring
      simp only [this, ← Finset.sum_mul, MonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with e
      · rw [(o _).1 (by simp [e])]
      · rw [(o _).2 (by simpa [inv_mul_eq_one, eq_comm] using e)]; simp
  obtain ⟨b, e⟩ := hg p A (∑ ω, .single ω (f ω)) n hp a (MonoidAlgebra.coeff_injective (Finsupp.ext fun b => Subtype.ext ((algebraMap ℚ_[p] ℂ_[p]).injective
    (mul_left_cancel₀ (Nat.cast_ne_zero.2 (Nat.card_pos (α := A)).ne') ((k b _).symm.trans (.trans (by simp only [map_pow, l, h, map_one]) (k b 1)))))))
  exact ⟨b, fun j => by rw [← l, e]; simp [L]⟩
theorem map_eq_one_of_pow_eq_one_of_not_dvd {I R : Type} [CommRing R] (e : MvPowerSeries I ℤ_[p] →+* R) {s} (s1 : constantCoeff s = 1) {m : ℕ} (c : ¬ p ∣ m) (h : e s ^ m = 1) : e s = 1 := by
  have u : IsUnit (∑ i ∈ Finset.range m, s ^ i) := isUnit_iff_constantCoeff.2 (by
    simpa [s1, PadicInt.isUnit_iff] using (Fact.out : p.Prime).coprime_iff_not_dvd.2 c)
  have := congrArg e (geom_sum_mul s m)
  rwa [map_sub, map_pow, h, map_one, sub_self, map_mul, (u.map e).mul_right_eq_zero, map_sub, map_one, sub_eq_zero] at this
end ProPGrothendieck.IR
