import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Statement
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.AuxiliaryFields
import Functoriality.SmallRank.EllipticCurves.GaloisImage.TeichmullerSection
import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.SphericalVector
import Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Functoriality.SmallRank.GaloisRepresentations.SingleFactorLifting.LocalExactness
import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.SolubleTower
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄ du md)
open TotallyRealModularity.G (HasLargeImage₂ LargeResidualData entriesInPrimeField ek)
noncomputable section
namespace TotallyRealModularity.PrimeFieldRepresentation
variable {l : ℕ} [Fact l.Prime]
def it {A : Type} [CommRing A] (s : GL (Fin 2) A) : GL (Fin 2) A :=
  ⟨(s⁻¹.val)ᵀ, s.valᵀ, by rw [← Matrix.transpose_mul]; simp, by rw [← Matrix.transpose_mul]; simp⟩

theorem invTranspose_mul₃ {A : Type} [CommRing A] (a b : GL (Fin 2) A) : it (a * b) = it a * it b :=
  Units.ext (by simp [it, mul_inv_rev, Matrix.transpose_mul])

theorem invTranspose_one {A : Type} [CommRing A] : it (1 : GL (Fin 2) A) = 1 := Units.ext (by simp [it])

theorem invTranspose_invTranspose₄ {A : Type} [CommRing A] (a : GL (Fin 2) A) : it (it a) = a := Units.ext (by
  show (((it a)⁻¹).val)ᵀ = a.val
  show (a.valᵀ)ᵀ = a.val
  simp)

theorem eq_of_invTranspose_eq {A : Type} [CommRing A] {a b : GL (Fin 2) A} (h : it a = it b) : a = b := by
  rw [← invTranspose_invTranspose₄ a, h, invTranspose_invTranspose₄]

theorem det_invTranspose_mul_det {A : Type} [CommRing A] (a : GL (Fin 2) A) : (it a).val.det * a.val.det = 1 := by
  show ((a⁻¹.val)ᵀ).det * a.val.det = 1
  rw [Matrix.det_transpose, ← Matrix.det_mul, ← Units.val_mul]; simp

abbrev io (l : ℕ) [Fact l.Prime] : ZMod l →+* kl l := EllipticTateModule.InertiaUnipotent.io l
abbrev mp (l : ℕ) [Fact l.Prime] : GL (Fin 2) (ZMod l) →* GL (Fin 2) (kl l) := Matrix.GeneralLinearGroup.map (io l)

theorem mp_inj {a b : GL (Fin 2) (ZMod l)} (h : mp l a = mp l b) : a = b := Units.ext (by
  ext i j
  exact (io l).injective (congrArg (fun s : GL (Fin 2) (kl l) => s.val i j) h))

theorem lift_ex (s : GL (Fin 2) (kl l)) (h : entriesInPrimeField l s) : ∃ t, mp l t = s := by
  have e : ∀ i j, ∃ y : ZMod l, io l y = s.val i j := fun i j =>
    (bot_le : (⊥ : Subfield (kl l)) ≤ (io l).fieldRange) (h i j)
  choose f hf using e
  have hm : (Matrix.of f).map (io l) = s.val := by ext i j; exact hf i j
  have d : (Matrix.of f).det ≠ 0 := fun z => by
    have : (s.val).det = 0 := by rw [← hm, ← RingHom.mapMatrix_apply, ← RingHom.map_det, z, map_zero]
    exact (Matrix.isUnits_det_units s).ne_zero this
  exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ d, Units.ext hm⟩

theorem io_eb_eq_ek (g : G) : io l (eb l g) = ek l g := by
  rw [ek, ← map_natCast (io l), ZMod.natCast_zmod_val]

theorem ex_r {F : Fld} {ρb : Rep 2 (kl l)} {k₀ : Subfield (kl l)} {Y : GL (Fin 2) (kl l)} (rs : LargeResidualData entriesInPrimeField F ρb k₀ Y)
    (dt : ∀ g ∈ Gal F, ek l g * (ρb g).val.det = 1) : ∃ r : Rep 2 (ZMod l), IsOpenKernelHom (Gal F) r ∧
      (∀ g ∈ Gal F, (r g).val.det = eb l g) ∧ ∀ g ∈ Gal F, ρb g = Y * mp l (it (r g)) * Y⁻¹ := by
  have ex : ∀ g : G, ∃ t, g ∈ Gal F → mp l t = Y⁻¹ * ρb g * Y := fun g => by
    by_cases h : g ∈ Gal F
    · obtain ⟨t, ht⟩ := lift_ex _ (rs.cnd g h)
      exact ⟨t, fun _ => ht⟩
    · exact ⟨1, fun c => (h c).elim⟩
  choose t ht using ex
  have hm := rs.fz.1
  have tm : ∀ a ∈ Gal F, ∀ b ∈ Gal F, t (a * b) = t a * t b := fun a ha b hb => mp_inj (by
    rw [map_mul, ht a ha, ht b hb, ht _ (mul_mem ha hb), hm a ha b hb]; group)
  obtain ⟨N, fN, kN⟩ := rs.fz.2
  refine ⟨fun g => it (t g), ⟨fun a ha b hb => by simp only [tm a ha b hb, invTranspose_mul₃], N, fN, fun g hg => ?_⟩,
    fun g hg => ?_, fun g hg => ?_⟩
  · have : t g = 1 := mp_inj (by rw [ht g hg.1, kN g hg, map_one]; group)
    simp [this, invTranspose_one]
  · apply (io l).injective
    have a := det_invTranspose_mul_det (t g)
    have b := dt g hg
    have c : (ρb g).val.det = io l (t g).val.det := by
      have : (mp l (t g)).val.det = io l (t g).val.det := (RingHom.map_det (io l) _).symm
      rw [← this, ht g hg]
      have y : (Y.val).det ≠ 0 := (Matrix.isUnits_det_units Y).ne_zero
      simp [Matrix.det_mul, mul_comm, y]
    have a' := congrArg (io l) a
    rw [map_mul, map_one] at a'
    rw [io_eb_eq_ek]
    rw [c] at b
    have u : io l (t g).val.det ≠ 0 := fun z => by simp [z] at b
    exact mul_right_cancel₀ u (a'.trans b.symm)
  · rw [invTranspose_invTranspose₄, ht g hg]; group

end TotallyRealModularity.PrimeFieldRepresentation
