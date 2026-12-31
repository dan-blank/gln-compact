import Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.PowerSums
import Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Functoriality.SmallRank.EllipticCurves.GaloisImage.SplitPrimes
import Functoriality.SmallRank.NumberFields.SUnits.Hermite
import Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial
open scoped Classical Matrix Pointwise nonZeroDivisors
open EllipticTateModule EllipticTateModule.ResidualFullImage
noncomputable section
namespace TotallyRealModularity.ResidualImagePowerSums
variable {l : ℕ} [Fact l.Prime]

theorem ex_lam {M : Fld} (hM : FiniteDimensional ℚ M) (hs : SplC l M) : Nonempty (M →+* ℚ_[l]) := by
  have : NumberField M := { to_charZero := inferInstance, to_finiteDimensional := hM }
  obtain ⟨P, hP, hl⟩ := AutomorphyLiftingStatement.exists_over (Fact.out : l.Prime)
  let x := WeilDeligneTheory.ptP M inferInstance P hP
  obtain ⟨τ, -⟩ := InertiaCyclotomicReciprocity.ex_at hs ((WeilDeligneTheory.R.mem_over (l := l) x.ov).1 hl)
  exact ⟨τ⟩

variable {k M : Fld} {a : Ideal Zb → M} {B : Finset ℕ} {lam : M →+* ℚ_[l]} {ρ : Rep 2 ℤ_[l]}
theorem full_of (mb : LatticeSystemMember k M a B lam ρ) {Z : GL (Fin 2) (ZMod l)}
    (h : ∀ s : GL (Fin 2) (ZMod l), s.val.det = 1 → ∃ g ∈ Gal k, Z * md ρ g * Z⁻¹ = s) : Full k ρ := by
  intro s hs
  obtain ⟨g, hg, e1⟩ := h (Z * s * Z⁻¹) (by rw [det_conj_zmod, hs])
  have e2 : md ρ g = s := mul_right_cancel (mul_left_cancel (a := Z) (by
    rw [← mul_assoc, ← mul_assoc]; exact e1) : md ρ g * Z⁻¹ = s * Z⁻¹)
  refine ⟨g, ⟨hg, mem_Gal_cyc.2 fun z hz => ?_⟩, e2⟩
  have d : (modCyclotomicCharacter l g : ZMod l) = 1 := by
    have := det_md₂ ρ g
    rw [e2, hs, mb.det g hg] at this
    exact this.symm
  rw [modCyclotomicCharacter_spec₂ g hz, d, ZMod.val_one, pow_one]

theorem ex_P (hk : FiniteDimensional ℚ k) (mb : LatticeSystemMember k M a B lam ρ) (hs : SplC l k) {m : ℕ} (hm : 0 < m) :
    ∃ P : Ideal Zb, P.IsMaximal ∧ Off B P ∧ ps (a P) (normOfPlaceUnder k P) m ^ 2 ≠ 4 * (normOfPlaceUnder k P : M) ^ m := by
  by_contra hn
  simp only [not_exists, not_and, not_not] at hn
  have c : Continuous fun g : Gal k => (ρ (g⁻¹ : Gal k)).val := mb.cont.domRestrict.comp continuous_inv
  have hZ : IsClosed {g : Gal k | ps (ρ (g⁻¹ : Gal k)).val.trace (ρ (g⁻¹ : Gal k)).val.det m ^ 2 =
      4 * (ρ (g⁻¹ : Gal k)).val.det ^ m} :=
    isClosed_eq ((ps_cont c.matrix_trace c.matrix_det m).pow 2) (continuous_const.mul (c.matrix_det.pow m))
  have all := ImaginaryQuadraticHeckeChar.mem_of_isClosed_of_frobenius_inv_mem (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) (insert l (B.filter Nat.Prime))
    (by simp +contextual [(Fact.out : l.Prime)]) hZ fun P hP off φ hφ => by
      have ho : Off B P := fun p h h' => off p (by simp [h, h'])
      have lP := off l (by simp)
      have e := congrArg lam (hn P hP ho)
      simp only [Set.mem_ofPred_eq, inv_inv]
      rw [mb.det φ hφ.1, ez_eq_qP_of_isFrob hk hP lP hφ]
      refine (show Function.Injective (PadicInt.Coe.ringHom (p := l)) from Subtype.val_injective) ?_
      rw [map_pow, ps_map, map_mul, map_pow, map_natCast, ← (mb.frob P hP ho lP).2 φ hφ, map_ofNat] at e
      rw [map_pow, ps_map, map_mul, map_pow, map_natCast, map_ofNat]
      exact e
  obtain ⟨P, hP, hl⟩ := AutomorphyLiftingStatement.exists_over (Fact.out : l.Prime)
  have hu : IsUnit ((l + 1 : ℕ) : ℤ_[l]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (by simp))
  obtain ⟨g, hg, e⟩ := EllipticTateModule.ine.2.1 l P hP hl hu.unit
  have gk : g ∈ Gal k := (Ine_le_Dec P).trans (hs P hP hl) hg
  have := all (⟨g, gk⟩ : Gal k)⁻¹
  simp only [Set.mem_ofPred_eq, inv_inv] at this
  rw [trace_eq_det_add_one_of_mem_inertia mb hP hl ⟨hg, gk⟩, mb.det g gk, e, IsUnit.unit_spec] at this
  generalize hx : ((l + 1 : ℕ) : ℤ_[l]) = x at this
  have e1 := ps_eq x 1 m
  rw [mul_one, one_pow] at e1
  rw [e1] at this
  have e2 : x ^ m - 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination this)
  rw [sub_eq_zero, ← hx] at e2
  have e3 : (l + 1) ^ m = 1 := by exact_mod_cast e2
  have := (Fact.out : l.Prime).pos
  rw [Nat.pow_eq_one] at e3
  omega
end TotallyRealModularity.ResidualImagePowerSums
