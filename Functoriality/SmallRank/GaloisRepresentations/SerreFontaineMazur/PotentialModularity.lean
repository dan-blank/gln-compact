import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
noncomputable section
namespace TotallyRealModularity.Pg
variable {l : ℕ} [Fact l.Prime]

theorem norm_lt {x : Ol l} (h : residue (Ol l) x = 0) : ‖(x : Ql l)‖ < 1 := by
  by_contra hn
  have h1 : ‖(x : Ql l)‖ = 1 := le_antisymm (mem_padicClosureIntegers_iff_norm_le_one₂.1 x.2) (not_lt.1 hn)
  have h0 : (x : Ql l) ≠ 0 := fun e => by simp [e] at h1
  have hu : IsUnit x := IsUnit.of_mul_eq_one
    (⟨(x : Ql l)⁻¹, mem_padicClosureIntegers_iff_norm_le_one₂.2 (by rw [norm_inv, h1, inv_one])⟩ : Ol l) (Subtype.ext (mul_inv_cancel₀ h0))
  exact (IsLocalRing.residue_eq_zero_iff x).1 h hu

theorem unramIn_of_SplC {E : Fld} (h : EllipticTateModule.SplC l E) : UnramIn l E := fun P hP hl g hg => h P hP hl (Ine_le_Dec P hg)

theorem near_of {F : Fld} {R : Rep 2 (Ol l)} (h : IsRep (Gal F) R) : ∃ N : Fld, FiniteDimensional ℚ N ∧
    ∀ g ∈ Gal F ⊓ Gal N, ∀ i j, ‖((gen R g).val - 1) i j‖ ≤ ‖(l : Ql l)‖ := by
  obtain ⟨U, hU, b⟩ := LocalLiftingRing.IsRep.near h (norm_pos_iff.2 (norm_natCast_lt_one_and_ne_zero (l := l)).2)
  obtain ⟨N, f, s⟩ := nhds_Gal hU
  exact ⟨N, f, fun g hg i j => (b g (s hg.2) hg.1 i j).le⟩

end TotallyRealModularity.Pg
end
end
