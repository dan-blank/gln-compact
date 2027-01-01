import GaussianModel.Ramanujan.AutomorphicInduction.MovedPlace
import GaussianModel.Ramanujan.AutomorphicInduction.SymmetricSquare
import GaussianModel.Ramanujan.AutomorphicInduction.QuadraticTwist
import GaussianModel.Ramanujan.Automorphic.QuadraticExtension
-- `MovedChars` and `CharExists` as theorems: the characters of `exists_moved_char` in the form the kernel and fact A ask for.
-- Classical sources: Grunwald-Wang (gln's `grunwaldWang_holds`); the quadratic field is gln's `exists_quadratic`.
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RankTwoByInduction
open NumberField IsDedekindDomain Filter AutomorphicRepresentationsGL ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.AutZ
open TransferCuspidality TransferCuspidality.LocalUnitEmbedding TransferCuspidality.UnitaryCharacterForms LocalCoefficients.BaseChangeRankOne
open scoped Classical Pointwise
variable {E : Type} [Field E] [NumberField E]

/-- gln's two embeddings of a completion into the ideles agree. -/
theorem locId_eq (v : P E) (y : (v.adicCompletion E)ˣ) : locId v y = iv v y := by
  refine (det_jFin v _).trans (congrArg (iv v) (Units.ext ?_))
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_one]
  simp [RamanujanSelberg.blockScalarDiagonal]

/-- The value of an unramified character does not depend on the uniformiser. -/
theorem valueAt_of (χ : (A E)ˣ →* Circle) {v : P E} (u : ∀ x : (v.adicCompletion E)ˣ, ‖x.1‖ = 1 → χ (locId v x) = 1) :
    ValueAt (Circle.toUnits.comp χ) v (χ (locId v (uf v))) := by
  have lu : lg v (uf v) = -1 := lg_of_norm v (by rw [zpow_neg_one]; exact SymplecticTransfer.norm_unif v)
  refine ⟨fun y => ?_, fun ϖ h => ?_⟩
  · rw [← locId_eq, MonoidHom.comp_apply, u, map_one]
    have hy : Valued.v (y : v.adicCompletion E) = 1 := (Valuation.integer.integers Valued.v).isUnit_iff_valuation_eq_one.1 y.isUnit
    rw [norm_lg, lg]
    exact (congrArg (fun t => SymplecticTransfer.qv v ^ WithZero.log t) hy).trans (by simp)
  · rw [← locId_eq, MonoidHom.comp_apply]
    have e : χ (locId v (ϖ * (uf v)⁻¹)) = 1 := u _ (by
      rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, norm_lg, norm_lg, lu, lg, show Valued.v ϖ.1 = _ from h, WithZero.log_exp]
      exact mul_inv_cancel₀ (zpow_ne_zero _ (one_pos.trans (one_lt v)).ne'))
    have m (x y) : locId v (x * y) = locId v x * locId v y := by simp only [locId_eq, map_mul]
    rw [← inv_mul_cancel_right ϖ (uf v), m, map_mul, e, one_mul]; rfl

/-- For `σ ≠ 1` and away from a suitable place that `σ` moves: a unitary character, with its values, no power of which is its own conjugate. -/
theorem exists_values {n : ℕ} (n0 : 0 < n) (σ : E ≃+* E) (ne : σ ≠ RingEquiv.refl _) : ∃ w : P E, plE σ w ≠ w ∧ ∀ w₀ : P E, w₀ ≠ w →
    ∃ (ψ : (A E)ˣ →* ℂˣ) (c : P E → ℂ), IsUnitaryHeckeCharacter ψ ∧ ValueAt ψ w₀ (c w₀) ∧ ‖c w₀‖ = 1 ∧ (∀ᶠ u in cofinite, ValueAt ψ u (c u)) ∧
      ¬ ∀ᶠ u : P E in cofinite, c (plE σ u) ^ n = c u ^ n := by
  obtain ⟨w, hw, all⟩ := exists_moved_char n0 σ ne
  refine ⟨w, hw, fun w₀ h₀ => ?_⟩
  obtain ⟨χ, hχ, one, no⟩ := all w₀ h₀
  refine ⟨Circle.toUnits.comp χ, fun u => χ (locId u (uf u)), ⟨continuous_subtype_val.comp hχ.1, fun z => Circle.norm_coe _, fun γ => ?_⟩,
    valueAt_of χ fun x _ => one x, Circle.norm_coe _, ?_, fun h => no (h.mono fun u e => Circle.ext (by simpa using e))⟩
  · rw [MonoidHom.comp_apply]; exact (congrArg Circle.toUnits (hχ.2 γ)).trans (map_one _)
  · filter_upwards [unr_ae (toH χ hχ)] with u hu
    refine valueAt_of χ fun x hx => Circle.ext ?_
    have := hu x hx
    rw [Hecke.loc_apply, toH_loc] at this
    exact congrArg Units.val this

section quadratic
variable {F : Type} [Field F] [NumberField F] [Algebra F E]

omit [NumberField F] in
theorem plE_symm_asIdeal (σ : Gal(E/F)) (u : P E) : (plE (σ.symm : E ≃+* E) u).asIdeal = σ • u.asIdeal := by
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  exact Iff.rfl

omit [NumberField E] [NumberField F] in
theorem fixes {σ : Gal(E/F)} (ne : σ ≠ 1) : (σ.symm : E ≃+* E) ≠ RingEquiv.refl _ := fun h =>
  ne (AlgEquiv.ext fun x => by simpa using (RingEquiv.congr_fun h (σ x)).symm)

/-- The hypothesis `ch` of the kernel holds for every quadratic extension. -/
theorem movedChars (two : Nat.card Gal(E/F) = 2) : MovedChars F E := fun n n0 => by
  obtain ⟨σ, hσ, only⟩ := (Nat.card_eq_two_iff' (1 : Gal(E/F))).1 two
  obtain ⟨w, hw, all⟩ := exists_values n0 _ (fixes hσ)
  obtain ⟨ψ, c, unit, -, -, ae, no⟩ := all _ hw
  obtain ⟨f, hf⟩ := (CuspidalityAssembly.localIsogenyCalculus_holds.ops E).1
  refine ⟨c, ⟨tF f unit, ?_⟩, fun τ hτ h => no ?_⟩
  · filter_upwards [hf, ae] with u s t
    have := satake_twist₃ u s t.1 t.2
    rwa [Multiset.map_singleton, mul_one] at this
  · obtain rfl := only τ hτ
    exact h.mono fun u k => k _ (plE_symm_asIdeal τ u)

omit [NumberField F] in
/-- At a place that every automorphism fixes: the characters fact A asks for. -/
theorem exists_at (two : Nat.card Gal(E/F) = 2) (w : P E) (inv : ∀ σ : Gal(E/F), σ • w.asIdeal = w.asIdeal) {n : ℕ} (n0 : 0 < n) :
    ∃ (ψ : (A E)ˣ →* ℂˣ) (c : P E → ℂ), IsUnitaryHeckeCharacter ψ ∧ ValueAt ψ w (c w) ∧ ‖c w‖ = 1 ∧ (∀ᶠ u in cofinite, ValueAt ψ u (c u)) ∧
      ∀ σ : Gal(E/F), σ ≠ 1 → ¬ ∀ᶠ u : P E in cofinite, ∀ u' : P E, u'.asIdeal = σ • u.asIdeal → c u' ^ n = c u ^ n := by
  obtain ⟨σ, hσ, uniq⟩ := (Nat.card_eq_two_iff' (1 : Gal(E/F))).1 two
  obtain ⟨m, hm, all⟩ := exists_values n0 _ (fixes hσ)
  obtain ⟨ψ, c, unit, at_w, nrm, ae, no⟩ := all w fun h => hm (h ▸ HeightOneSpectrum.ext ((plE_symm_asIdeal σ w).trans (inv σ)))
  refine ⟨ψ, c, unit, at_w, nrm, ae, fun τ hτ h => no ?_⟩
  obtain rfl := uniq τ hτ
  exact h.mono fun u k => k _ (plE_symm_asIdeal τ u)

/-- Over an inert place there is one place, unramified, and every automorphism fixes it. -/
theorem charExists : CharExists := fun F _ _ v => by
  obtain ⟨u, hu⟩ : ∃ u : P F, u ≠ v := exists_ne v
  obtain ⟨E, _, _, _, two, -, w, hw⟩ := RamanujanBound.Cusp.exists_quadratic hu
  have quad : Algebra.IsQuadraticExtension F E := ⟨two⟩
  have gal : IsGalois F E := inferInstance
  have le : v.asIdeal ≤ w.asIdeal.under (𝓞 F) := hw ▸ Ideal.le_comap_map
  have under : w.under (𝓞 F) = v := HeightOneSpectrum.ext (v.isMaximal.eq_of_le (Ideal.IsPrime.ne_top inferInstance) le).symm
  have only (w' : P E) : w'.under (𝓞 F) = v ↔ w' = w := by
    refine ⟨fun h => HeightOneSpectrum.ext (w.isMaximal.eq_of_le w'.isPrime.ne_top ?_).symm, fun h => h ▸ under⟩
    rw [← hw, ← h]; exact Ideal.map_comap_le
  have ram : w.asIdeal.ramificationIdx (𝓞 F) = 1 := by
    have lies : w.asIdeal.LiesOver v.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal under).symm⟩
    rw [← Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot]
    refine Ideal.ramificationIdx'_spec (by rw [hw, pow_one]) fun h => ?_
    rw [hw] at h
    exact (Ideal.pow_right_strictAnti _ w.ne_bot w.isPrime.ne_top (by norm_num : 1 < 1 + 1)).not_ge (by simpa using h)
  have inv (σ : Gal(E/F)) : σ • w.asIdeal = w.asIdeal := by
    rw [← hw]
    show Ideal.map _ (Ideal.map _ _) = _
    rw [Ideal.map_map]; congr 1
    ext x; exact σ.commutes (x : F)
  exact ⟨E, _, _, _, w, gal, two, only, ram, (PlacesOfExtension.degPos w).ne', fun n n0 => exists_at ((IsGalois.card_aut_eq_finrank F E).trans two) w inv n0⟩
end quadratic
open RamanujanSelberg in
/-- Fact A from the transfers alone: the Ramanujan bound in every rank, without the rank-two geometry. -/
theorem ramanujan_of_transfers (trans : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E], C1 F E ∧ BaseChangeExists F E) (n : ℕ) :
    RamanujanBound.Statement.Ramanujan n := ramanujan trans charExists n
end RankTwoByInduction
