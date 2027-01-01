import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ExactBaseChange
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.SphericalVector
import Functoriality.SmallRank.PadicGroups.IwahoriSegments.IwahoriLevel
import Functoriality.SmallRank.LFunctions.EpsilonFactors.MackeyDecomposition
section
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.IwahoriLevelLocal
section
open AutomorphicRepresentationsGL TotallyRealModularity.CentralCharacterSatake
open AutomorphicComparison (GLv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem sat_prod (π : Cusp K (Fin n)) (hω : π.IsCC (Hecke.one K)) (v) (hs : (π.loc v).Sph) : (RamanujanSelberg.satR π v).prod = 1 := by
  obtain ⟨-, -, hS, hM⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds K n π v
  obtain ⟨α, hα⟩ := hS.1 hs
  have hc : IsLocalCentralCharacter (π.loc v) ((Hecke.one K).loc v) := (LocalHarmonicAnalysis.locAll.1 K n π v).2.2.2.2.2.1 _ hω
  rw [hM α hα]
  obtain ⟨y, y0, hy⟩ := hs
  obtain ⟨hK, -, -, hH⟩ := RamanujanSelberg.hkL K n v
  have hy' : ∀ k ∈ RamanujanSelberg.KO v n, (π.loc v).π k y = y := fun k hk => hy k (hK ▸ hk)
  have key := (hH (SymplecticTransfer.unif v) UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif n le_rfl).2 (π.loc v) α y hα hy'
  rw [dia_eq_scalar] at key
  set T : GLv (Fin n) v := GeneralLinearGroup.scalar (Fin n) (SymplecticTransfer.unif v) with hT
  have orb : MulAction.orbit (RamanujanSelberg.KO v n) ((T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n) = {((T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n)} := by
    ext h
    simp only [Set.mem_singleton_iff, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨k, rfl⟩
      show ((k.1 * T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n) = _
      rw [show k.1 * T = T * k.1 from sc_comm _ _]
      exact QuotientGroup.eq.2 (by rw [show (T * k.1)⁻¹ * T = k.1⁻¹ by group]; exact (RamanujanSelberg.KO v n).inv_mem k.2)
    · rintro rfl; exact ⟨1, one_smul _ _⟩
  rw [orb, finsum_mem_singleton] at key
  have hm := (RamanujanSelberg.KO v n).inv_mem (QuotientGroup.eq.1 (QuotientGroup.out_eq' ((T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n)))
  generalize hO : Quotient.out ((T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n) = O at key hm
  have e1 : O = T * (O⁻¹ * T)⁻¹ := by group
  rw [e1, map_mul, Module.End.mul_apply, hy' _ hm, hc (SymplecticTransfer.unif v), esymm_card_eq_prod₂] at key
  have e2 : (Hecke.one K).loc v (SymplecticTransfer.unif v) = 1 := by simp [Hecke.loc_apply, Hecke.one]
  rw [e2] at key
  exact smul_left_injective ℂ y0 (by simpa using key.symm)
end
end TotallyRealModularity.IwahoriLevelLocal
end
end
