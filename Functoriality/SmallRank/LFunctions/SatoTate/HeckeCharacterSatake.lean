import Functoriality.SmallRank.LFunctions.SatoTate.IntermediateStatements
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.Assembly.TensorProduct.FromCohomology
import Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.SatakeParameters
import Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnramifiedCharacters
import Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.SymmetricSquarePoles
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinSatoTate.HeckeCharacterSatake₂
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
variable {k : Fld} [NumberField k]
theorem localComponentClass_heckeCharacter (χ : Hecke k) (v : AutomorphicTensorProduct.Pl k) : AutomorphicTensorProduct.localComponentClass χ.cusp v = ch (lch χ v) := by
  have i : AutomorphicRepresentationsGL.IsIsomorphicRep (χ.cusp.loc v) (LocalCoefficients.chr (ptV k v) (lch χ v)) :=
    AutomorphicRepresentationsGL.Lc.RIso.symm ((LocalCoefficients.locF_holds _ _ _ v).2.2.1 _ (χ.isLoc v))
  exact LocalHarmonicAnalysis.ClassTwistDual.class_eq_of_iso i
theorem ord_eq_one_of_norm_eq_inv {v : AutomorphicTensorProduct.Pl k} (x : (ptV k v).Kˣ) (hx : ‖x.val‖ = (SymplecticTransfer.qv v)⁻¹) :
    WeilDeligneTheory.E.F.od x = 1 := by
  have n1 : ‖x.val‖ = SymplecticTransfer.qv (ptV k v).v ^ (-WeilDeligneTheory.E.F.od x) := SymplecticTransfer.norm_of_val _ (WeilDeligneTheory.E.F.valued_eq_exp_neg_ord₂ x)
  have n2 : SymplecticTransfer.qv v ^ (-WeilDeligneTheory.E.F.od x) = SymplecticTransfer.qv v ^ (-1 : ℤ) := by
    rw [zpow_neg_one, ← hx]; exact n1.symm
  have := zpow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ v) (SymplecticTransfer.one_lt_residueCard₇ v).ne' n2
  omega
theorem nu_val {v : AutomorphicTensorProduct.Pl k} (z : ℂ) (x : (ptV k v).Kˣ) (hx : ‖x.val‖ = (SymplecticTransfer.qv v)⁻¹) :
    (nu (ptV k v) z x : ℂ) = (SymplecticTransfer.qv v : ℂ) ^ (-z) := by
  rw [PolarisedDeformation.kb.normPowerChar_apply_eq_cpow, ord_eq_one_of_norm_eq_inv _ hx]
  show ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ _ = _
  simp
theorem sat_char (v0 : AutomorphicTensorProduct.Pl k) (χ : Hecke k) : ∀ᶠ v in cofinite, ∀ x : (AdelicSymplecticBasics.Fv k v)ˣ,
    ‖(x : AdelicSymplecticBasics.Fv k v)‖ = (SymplecticTransfer.qv v)⁻¹ → AutomorphicTensorProduct.sat (χ.cusp.loc v) = {(χ.χ (localIdeleEmbedding₂ v x) : ℂ)} := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hs⟩ := AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds k 1 χ.cusp v0 one_pos
  filter_upwards [hs] with v hv x hx
  obtain ⟨-, -, -, -, -, -, -, -, -, hz, -, -, -⟩ := AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds k 1 χ.cusp v one_pos
  obtain ⟨-, Z, h1, h2⟩ := hz hv
  rw [localComponentClass_heckeCharacter, (cuspidal_charClass (χ.loc_cont v)).supp] at h2
  obtain ⟨z, rfl⟩ := Multiset.card_eq_one.1 (by simpa using (congrArg Multiset.card h2).symm)
  have e : lch χ v = nu _ z := charClass_injective (by simpa using h2)
  have e2 : (χ.χ (localIdeleEmbedding₂ v x) : ℂ) = (nu (ptV k v) z x : ℂ) := by
    rw [← e]; exact congrArg Units.val (Hecke.loc_apply _ _ _).symm
  rw [h1, e2, nu_val z x hx]
  simp
end ArtinSatoTate.HeckeCharacterSatake₂
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinSatoTate.HeckeCharacterSatake₂
open AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Fv)
abbrev Q := MaassForm.RatAsTotallyRealField.K
variable (e : AutomorphicTensorProduct.Pl Q ≃ Nat.Primes)
  (he : ∀ v, ArtinSatoTate.PlaceNorm₂ v = e v ∧ SymplecticTransfer.qv v = (e v : ℕ) ∧ ‖((e v : ℕ) : AdelicSymplecticBasics.Fv Q v)‖ = ((e v : ℕ) : ℝ)⁻¹)
include he
end ArtinSatoTate.HeckeCharacterSatake₂
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinSatoTate.HeckeCharacterSatake₂
open AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Fv)
def uq (a : ℕ) (h : a ≠ 0) : Qˣ := Units.mk0 (a : Q) (Nat.cast_ne_zero.2 h)
@[simp] theorem algebraMap_natUnit (a h w) : algebraMap Q (Fv Q w) (uq a h) = (a : Fv Q w) := by simp [uq]
end ArtinSatoTate.HeckeCharacterSatake₂
end
end
