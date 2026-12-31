import ArtinConjecture.GaloisFields.Statements.AutomorphicForms.LocalGodementJacquet
import ArtinConjecture.GaloisFields.Statements.WeilRepresentation.Defs
import ArtinConjecture.GaloisFields.LFunctions.GodementJacquetLocal.AbsoluteConvergence
import ArtinConjecture.GaloisFields.LFunctions.GodementJacquet.ZetaIntegralGL1
import ArtinConjecture.GaloisFields.HeckeAlgebras.ParahoricEigenline.BlockMatrices
import ArtinConjecture.GaloisFields.HeckeAlgebras.FlathDecomposition.LocalFixedSpaces
set_option autoImplicit false
open MeasureTheory Matrix LocalCorrespondence ArtinGalois.AutZ
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.FixedVectorsInvariantFunctionals
variable {x : LF} {n : ℕ}

def fixSub {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (x.G n) V) (v : V) : Subgroup (x.G n) where
  carrier := {g | π g v = v}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_mul, Module.End.mul_apply, hb, ha]
  inv_mem' := fun {a} ha => by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    nth_rw 1 [← ha]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem fixSub_open (σ : Irr x n) (v : σ.V) : IsOpen (fixSub σ.π v : Set (x.G n)) := σ.smooth v

variable {σ τ : Irr x n} {B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ}

theorem isOpen_integralMaximalCompact : IsOpen ((RamanujanSelberg.KO x.v n : Subgroup (x.G n)) : Set (x.G n)) := by
  have : ((RamanujanSelberg.KO x.v n : Subgroup (x.G n)) : Set (x.G n)) =
      ⋂ a : Fin n, ⋂ b : Fin n, ((fun g : x.G n => g.val a b) ⁻¹' (x.v.adicCompletionIntegers x.F : Set x.K) ∩
        (fun g : x.G n => (g⁻¹).val a b) ⁻¹' (x.v.adicCompletionIntegers x.F : Set x.K)) := by
    ext g
    simp only [SetLike.mem_coe, ArtinGaloisProofs.f43.mem_integralGL_iff_hasIntegralEntries, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage]
    exact ⟨fun h a b => ⟨h.1 a b, h.2 a b⟩, fun h => ⟨fun a b => (h a b).1, fun a b => (h a b).2⟩⟩
  rw [this]
  exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
    ((Valued.isOpen_valuationSubring _).preimage (Units.continuous_val.matrix_elem a b)).inter
      ((Valued.isOpen_valuationSubring _).preimage (Units.continuous_coe_inv.matrix_elem a b))

abbrev characterDetKer (η : x.Kˣ →* ℂˣ) : Subgroup (x.G n) := (η.comp (GeneralLinearGroup.det : x.G n →* x.Kˣ)).ker

def twist (τ : Irr x n) (η : x.Kˣ →* ℂˣ) (hη : IsOpen ((characterDetKer η : Subgroup (x.G n)) : Set (x.G n))) : Irr x n where
  V := τ.V
  π := { toFun := fun g => (η (GeneralLinearGroup.det g) : ℂ) • τ.π g
         map_one' := by simp
         map_mul' := fun g h => by
           rw [map_mul, map_mul, map_mul, Units.val_mul, smul_mul_smul_comm] }
  smooth := fun a => by
    have hop := (fixSub_open τ a).inter hη
    exact Subgroup.isOpen_mono (H₁ := fixSub τ.π a ⊓ characterDetKer η)
      (H₂ := fixSub (x := x) (n := n) { toFun := fun g => (η (GeneralLinearGroup.det g) : ℂ) • τ.π g
                                        map_one' := by simp
                                        map_mul' := fun g h => by
                                          rw [map_mul, map_mul, map_mul, Units.val_mul, smul_mul_smul_comm] } a)
      (fun g hg => by
        obtain ⟨h1, h2⟩ := hg
        have e1 : τ.π g a = a := h1
        have e2 : η (GeneralLinearGroup.det g) = 1 := h2
        show (η (GeneralLinearGroup.det g) : ℂ) • τ.π g a = a
        rw [e1, e2, Units.val_one, one_smul]) hop
  irr := by
    have := τ.irr
    refine (OrderIso.isSimpleOrder_iff (β := Subrepresentation τ.π) ?_).2 this
    exact
      { toFun := fun S => ⟨S.toSubmodule, fun g v hv => by
          have h : (η (GeneralLinearGroup.det g) : ℂ) • τ.π g v ∈ S.toSubmodule := S.apply_mem_toSubmodule g hv
          simpa using S.toSubmodule.smul_mem ((η (GeneralLinearGroup.det g) : ℂ))⁻¹ h⟩
        invFun := fun S => ⟨S.toSubmodule, fun g v hv => S.toSubmodule.smul_mem _ (S.apply_mem_toSubmodule g hv)⟩
        left_inv := fun S => rfl
        right_inv := fun S => rfl
        map_rel_iff' := Iff.rfl }

end ArtinGaloisProofs.FixedVectorsInvariantFunctionals
