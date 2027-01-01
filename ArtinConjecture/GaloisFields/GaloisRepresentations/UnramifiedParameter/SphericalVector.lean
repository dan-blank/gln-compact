import Mathlib
import ArtinConjecture.GaloisFields.Statements.AutomorphicForms.Defs
import ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.CentralCharacter
import ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.SphericalCuspidal
import ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.SatakeParameters
import Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Reciprocity.RegularWeight.PadicGroups.LocalLanglands.InductionAndRestriction
import Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
import Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.StrongMultiplicityOne
set_option autoImplicit false
open NumberField Filter
noncomputable section
namespace ArtinGaloisProofs.UnramifiedWeilDeligneSum
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def rp0 {v : RamanujanSelberg.Pl F} (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n) : Rp (GLv (Fin n) v) := ⟨σ.V, σ.π⟩

theorem stab_open {v : RamanujanSelberg.Pl F} (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n) (T : σ.V →ₗ[ℂ] (RamanujanSelberg.G F n → ℂ))
    (hTe : ∀ g y x, T (σ.π g y) x = T y (x * RamanujanSelberg.finitePlaceEmbedding v g)) (y0 : σ.V) :
    IsOpen {k | ∀ g, T y0 (g * RamanujanSelberg.finitePlaceEmbedding v k) = T y0 g} := by
  let S : Subgroup (GL (Fin n) (v.adicCompletion F)) :=
    { carrier := {k | ∀ g, T y0 (g * RamanujanSelberg.finitePlaceEmbedding v k) = T y0 g}
      one_mem' := fun g => by simp
      mul_mem' := fun {a b} ha hb g => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [map_mul, ← mul_assoc, hb, ha]
      inv_mem' := fun {a} ha g => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        have := ha (g * RamanujanSelberg.finitePlaceEmbedding v a⁻¹)
        rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
        exact this.symm }
  let Sb : Subgroup (GL (Fin n) (v.adicCompletion F)) :=
    { carrier := {k | σ.π k y0 = y0}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [map_mul, Module.End.mul_apply, hb, ha]
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        calc σ.π a⁻¹ y0 = σ.π a⁻¹ (σ.π a y0) := by rw [ha]
          _ = y0 := by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] }
  have hle : Sb ≤ S := fun k hk g => by
    have e1 : σ.π k y0 = y0 := hk
    show T y0 (g * RamanujanSelberg.finitePlaceEmbedding v k) = T y0 g
    rw [← hTe, e1]
  exact Subgroup.isOpen_mono (H₂ := S) hle (σ.smooth y0)

theorem component_iso_local_of_linked (hn : 0 < n) {v : RamanujanSelberg.Pl F} {φ : RamanujanSelberg.G F n → ℂ} {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n} (h : ArtinGalois.Aut.Loc v φ σ)
    (π : AutomorphicRepresentationsGL.Cusp F (Fin n)) (hL : RamanujanSelberg.Link φ π) : AutomorphicRepresentationsGL.IsIsomorphicRep (rp0 σ) (π.loc v) := by
  obtain ⟨hf, T, hT0, hTe, hTc⟩ := h
  obtain ⟨y0, hy0⟩ : ∃ y0, T y0 ≠ 0 := by
    by_contra c; push Not at c; exact hT0 (LinearMap.ext c)
  obtain ⟨hc, hs⟩ := hTc y0 hy0
  obtain ⟨π', -, hL'⟩ : ∃ π' : AutomorphicRepresentationsGL.Cusp F (Fin n), π'.Unitary ∧ RamanujanSelberg.Link (T y0) π' := RamanujanSelberg.down F ⟨n, hn, T y0, hc⟩
  obtain ⟨y, hy, hA⟩ := hL'.1 v (stab_open σ T hTe y0)
  obtain ⟨e, he⟩ := RegularReciprocity.WeilDeligneComparison₂.schur σ.π (π'.loc v).π (RegularReciprocity.WeilDeligneComparison₂.irred_of σ) (RamanujanSelberg.satakeLocalComponentProperties_holds F n π' v).1.2 y0 y hy
    fun ι _ c g hz => hA ι c g fun x => by
      have := congrArg (fun z => T z x) hz
      simpa [map_sum, Finset.sum_apply, hTe] using this
  have hsat : ∀ᶠ u in Filter.cofinite, RamanujanSelberg.satR π' u = RamanujanSelberg.satR π u := by
    filter_upwards [hf, hs] with u ha h1
    obtain ⟨a, ha⟩ := ha
    rw [((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F n (T y0) π' u hL').1 a (h1 a ha)).2,
      ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F n φ π u hL).1 a ha).2]
  exact RegularReciprocity.WeilDeligneComparison₂.repIso_trans ⟨e, he⟩ (RamanujanSelberg.strongMultiplicityOneSatake_holds F n π' π hn hsat v).1

end ArtinGaloisProofs.UnramifiedWeilDeligneSum
