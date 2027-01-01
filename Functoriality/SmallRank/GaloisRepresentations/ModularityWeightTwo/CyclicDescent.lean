import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.PairingOfInductions
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ExactBaseChange
import Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
import Functoriality.SmallRank.AutomorphicForms.ArthurClozel.StrongLifting
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.QuadraticExtensionPlaces
import Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Functoriality.SmallRank.GaloisRepresentations.Basics.FrobeniusEigenvalues
import Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.GaloisGroups
import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.InducedTraces
import Functoriality.SmallRank.EllipticCurves.RealJInvariant.QuadraticCharacter
import Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SolubleSteps
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Statement
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.CentralCharacter
import Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.NormLift
import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.PotentialModularity
import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
section
open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp UC)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly)
open AutomorphicTensorProduct (Isob CF cf satI WBC IsWeakAutomorphicInduction)
noncomputable section
namespace TotallyRealModularity.PrimeCyclicDescent
variable {l : ℕ} [Fact l.Prime]
def nt (ι : Ql l ≃+* ℂ) (k : Fld) (r : Rep 2 (Ql l)) (P : Ideal Zb) : ℂ :=
  if P.IsMaximal ∧ Unram k P r then
    ι (r (Classical.epsilon fun φ => IsFrob k P φ)⁻¹).val.trace / ((√(GaloisComparison.qq k P) : ℝ) : ℂ) else 0
end TotallyRealModularity.PrimeCyclicDescent
end
end
section
open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Matrix
open AutomorphicRepresentationsGL (Cusp UC Hecke)
open PolarisedDeformation (pt Sph)
open AutomorphicTensorProduct (Isob cf satI WBC und fd)
open AutomorphicComparison (Rp GLv)
noncomputable section
namespace TotallyRealModularity.CyclicDescentNormLemmas
theorem loc_prod {K : Type} [Field K] [NumberField K] {n : ℕ} (π : Cusp K (Fin n)) {ω : Hecke K} (hω : π.IsCC ω) (v)
    (hs : (π.loc v).Sph) : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (ω.loc v) ∧ ((ω.loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ) = (RamanujanSelberg.satR π v).prod := by
  obtain ⟨-, -, hS, hM⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds K n π v
  obtain ⟨α, hα⟩ := hS.1 hs
  have hc : AutomorphicRepresentationsGL.IsLocalCentralCharacter (π.loc v) (ω.loc v) := (LocalHarmonicAnalysis.locAll.1 K n π v).2.2.2.2.2.1 ω hω
  obtain ⟨y, y0, hy⟩ := hs
  have hu : ∀ u : (AdelicSymplecticBasics.Fv K v)ˣ, ‖u.val‖ = 1 → ω.loc v u = 1 := fun u h => Units.ext (smul_left_injective ℂ y0 (by
    have := hy _ (CentralCharacterSatake.sc_k v u h)
    rw [hc u] at this
    simpa using this))
  refine ⟨hu, ?_⟩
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
  rw [CentralCharacterSatake.esymm_card_eq_prod₂, ← hM α hα] at key
  exact smul_left_injective ℂ y0 (by simpa using key)
end TotallyRealModularity.CyclicDescentNormLemmas
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
open PolarisedDeformation (Big)
open EllipticTateModule (IsOpenKernelHom)
noncomputable section
namespace TotallyRealModularity.CyclicDescentNormLemmas
open G Pg
variable {l : ℕ} [Fact l.Prime]
theorem ek_mul_det_red_eq_one {R : Rep 2 (Ol l)} {g : G} (h : eps l g * (gen R g).val.det = 1) : ek l g * (red R g).val.det = 1 := by
  obtain ⟨e, h1, h2⟩ := eps_res (l := l) g
  have d1 : (gen R g).val.det = (((R g).val.det : Ol l) : Ql l) := (RingHom.map_det (algebraMap (Ol l) (Ql l)) _).symm
  have d2 : (red R g).val.det = residue (Ol l) (R g).val.det := (RingHom.map_det (residue (Ol l)) _).symm
  have e1 : e * (R g).val.det = 1 := Subtype.ext (by
    show (e : Ql l) * (((R g).val.det : Ol l) : Ql l) = 1
    rw [h1, ← d1, h])
  have k : ek l g = residue (Ol l) e := by
    rw [h2, ek, ZMod.natCast_val]
    rfl
  rw [k, d2, ← map_mul, e1, map_one]
end TotallyRealModularity.CyclicDescentNormLemmas
end
end
