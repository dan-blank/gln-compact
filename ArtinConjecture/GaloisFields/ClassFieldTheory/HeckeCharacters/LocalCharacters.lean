import ArtinConjecture.GaloisFields.ClassFieldTheory.HeckeCharacters.CentralSatakeParameters
import ArtinConjecture.GaloisFields.Adeles.HeckeCharacterApproximation.FinitePlaces
import Functoriality.SmallRank.AutomorphicForms.Temperedness.GlobalConverse
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix Topology
noncomputable section
namespace ArtinGaloisProofs.F8B_hk2
open ArtinGalois.Fam.F8B_hk2 ArtinGalois.Aut
open LocalCorrespondence (lf)
variable {K : Type} [Field K] [NumberField K]

theorem char_val {G : Type} [CommGroup G] {v : RamanujanSelberg.Pl K} (ψ : (v.adicCompletion K)ˣ →* G)
    (h1 : ∀ k : (v.adicCompletionIntegers K)ˣ, ψ (Units.map ((v.adicCompletionIntegers K).subtype : _ →* _) k) = 1)
    {ϖ : (v.adicCompletion K)ˣ} (hϖ : RamanujanSelberg.Unif v ϖ) (y : (v.adicCompletion K)ˣ) (m : ℤ)
    (hy : Valued.v (y : v.adicCompletion K) = WithZero.exp m) : ψ y = ψ ϖ ^ (-m) := by
  have hu : Valued.v ((y * ϖ ^ m : (v.adicCompletion K)ˣ) : v.adicCompletion K) = 1 := by
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, hy, hϖ, ← WithZero.exp_zsmul,
      ← WithZero.exp_add]
    simp
  have hu' : Valued.v (((y * ϖ ^ m)⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K) = 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hu, inv_one]
  obtain ⟨k, hk⟩ := ArtinGaloisProofs.HeckeCharacterOfForm.sub_unit (v.adicCompletionIntegers K).toSubring (y * ϖ ^ m)
    ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 hu.le)
    ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 hu'.le)
  have := h1 k
  erw [hk] at this
  rw [map_mul, map_zpow] at this
  rw [_root_.zpow_neg, eq_inv_iff_mul_eq_one]
  exact this

theorem exists_val {v : RamanujanSelberg.Pl K} (y : (v.adicCompletion K)ˣ) : ∃ m : ℤ, Valued.v (y : v.adicCompletion K) = WithZero.exp m :=
  ⟨_, (WithZero.exp_log (by simp)).symm⟩

theorem exists_integral_unit_of_valuation_eq_one {v : RamanujanSelberg.Pl K} (x : (v.adicCompletion K)ˣ) (h : Valued.v (x : v.adicCompletion K) = 1) :
    ∃ k : (v.adicCompletionIntegers K)ˣ, Units.map ((v.adicCompletionIntegers K).subtype : _ →* _) k = x := by
  have h' : Valued.v ((x⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K) = 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, h, inv_one]
  exact ArtinGaloisProofs.HeckeCharacterOfForm.sub_unit (v.adicCompletionIntegers K).toSubring x
    ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 h.le)
    ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 h'.le)

end ArtinGaloisProofs.F8B_hk2
