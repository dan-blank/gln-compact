import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.EqualTracesConjugate
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.CentralCharacter
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.StatementComparison
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
open scoped Classical
open NumberField Filter Matrix
set_option linter.unusedVariables false
noncomputable section
namespace TotallyRealModularity.NumberFieldModelTransfer
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicComparison (Rp GLv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem prod_one (π : Cusp K (Fin n)) {ω : Hecke K} (hω : π.IsCC ω) (v) (hs : (π.loc v).Sph) (h1 : ω.loc v = 1) :
    (RamanujanSelberg.satR π v).prod = 1 := by
  obtain ⟨-, -, hS, hM⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds K n π v
  obtain ⟨α, hα⟩ := hS.1 hs
  have hc : IsLocalCentralCharacter (π.loc v) (ω.loc v) := (LocalHarmonicAnalysis.locAll.1 K n π v).2.2.2.2.2.1 ω hω
  rw [hM α hα]
  obtain ⟨y, y0, hy⟩ := hs
  obtain ⟨hK, -, -, hH⟩ := RamanujanSelberg.hkL K n v
  have hy' : ∀ k ∈ RamanujanSelberg.KO v n, (π.loc v).π k y = y := fun k hk => hy k (hK ▸ hk)
  have key := (hH (SymplecticTransfer.unif v) UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif n le_rfl).2 (π.loc v) α y hα hy'
  rw [CentralCharacterSatake.dia_eq_scalar] at key
  set T : GLv (Fin n) v := GeneralLinearGroup.scalar (Fin n) (SymplecticTransfer.unif v) with hT
  have orb : MulAction.orbit (RamanujanSelberg.KO v n) ((T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n) = {((T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n)} := by
    ext h
    simp only [Set.mem_singleton_iff, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨k, rfl⟩
      show ((k.1 * T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n) = _
      rw [show k.1 * T = T * k.1 from CentralCharacterSatake.sc_comm _ _]
      exact QuotientGroup.eq.2 (by rw [show (T * k.1)⁻¹ * T = k.1⁻¹ by group]; exact (RamanujanSelberg.KO v n).inv_mem k.2)
    · rintro rfl; exact ⟨1, one_smul _ _⟩
  rw [orb, finsum_mem_singleton] at key
  have hm := (RamanujanSelberg.KO v n).inv_mem (QuotientGroup.eq.1 (QuotientGroup.out_eq' ((T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n)))
  generalize hO : Quotient.out ((T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n) = O at key hm
  have e1 : O = T * (O⁻¹ * T)⁻¹ := by group
  rw [e1, map_mul, Module.End.mul_apply, hy' _ hm, hc (SymplecticTransfer.unif v)] at key
  rw [CentralCharacterSatake.esymm_card_eq_prod₂] at key
  rw [h1] at key
  exact (smul_left_injective ℂ y0 (by simpa using key)).symm
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
theorem numberFieldModelExists_holds : NumberFieldModelExists := by
  intro F _ _
  let f : F →ₐ[ℚ] Qb := IsAlgClosed.lift
  let k : Fld := f.fieldRange
  let σ : k ≃+* F := (AlgEquiv.ofInjectiveField f).symm.toRingEquiv
  have : IsAlgClosure k Qb := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) k⟩
  let τ : Qb ≃+* AlgebraicClosure F := IsAlgClosure.equivOfEquiv Qb (AlgebraicClosure F) σ
  have hτ : ∀ x : k, τ x = algebraMap F _ (σ x) := fun x =>
    IsAlgClosure.equivOfEquiv_algebraMap Qb (AlgebraicClosure F) σ x
  let c : ∀ g ∈ Gal k, Γ F := fun g hg => AlgEquiv.ofRingEquiv (f := (τ.symm.trans g.toRingEquiv).trans τ) fun a => by
    obtain ⟨x, rfl⟩ := σ.surjective a
    have h1 : τ.symm (algebraMap F (AlgebraicClosure F) (σ x)) = x := by rw [← hτ, RingEquiv.symm_apply_apply]
    have h2 : g (x : Qb) = x := hg x
    show τ (g (τ.symm _)) = _
    rw [h1, h2, hτ]
  refine ⟨k, σ, τ, fun g => if h : g ∈ Gal k then c g h else 1, hτ, fun g hg z => ?_⟩
  rw [dif_pos hg]
  show τ (g (τ.symm (τ z))) = _
  rw [RingEquiv.symm_apply_apply]
end TotallyRealModularity.NumberFieldModelTransfer
