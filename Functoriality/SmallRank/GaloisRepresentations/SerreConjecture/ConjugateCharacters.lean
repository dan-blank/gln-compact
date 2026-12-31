import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.CrystallineDeterminant
import Functoriality.SmallRank.GaloisRepresentations.SerreNebentypus.Finiteness
import Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.TypeAndThorneRelation
section
open scoped Matrix Pointwise Topology Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PadicHodge PH WeilDeligneTheory WeilDeligneTheory.A
noncomputable section
namespace TotallyRealModularity.H.i
variable {l : ℕ} [Fact l.Prime] {k : Fld} {P : Ideal Zb} {s : G}
theorem res_comp (j : Qb →+* Ql l) (s : G) (γ : PadicHodge.Γ l) : res (j.comp (s : Qb →+* Qb)) γ = s⁻¹ * res j γ * s := by
  have e : ∀ y, s (res (j.comp (s : Qb →+* Qb)) γ y) = res j γ (s y) := fun y => j.injective (by
    have := res_spec (j.comp (s : Qb →+* Qb)) γ y
    simp only [RingHom.comp_apply, RingHom.coe_coe] at this
    rw [this, res_spec])
  ext y
  have := e y
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← this]
  exact (s.symm_apply_apply _).symm
theorem rep_tw {H : Subgroup G} {n : ℕ} {r : Rep n (Ol l)} {θ : G → (Ol l)ˣ} (hr : IsRep H r) (hθ : TensorProductLifting.IsCh H θ) :
    IsRep H (TensorProductLifting.tw r θ) := by
  have d : IsRep H (TensorProductLifting.dg fun _ : Fin n => θ) := TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => hθ
  have sc : ∀ g, (TensorProductLifting.dg (fun _ : Fin n => θ) g).val = (θ g : Ol l) • 1 := fun g => by
    rw [TensorProductLifting.diagonalCharacters_val₂]
    ext i j
    by_cases e : i = j <;> simp [Matrix.diagonal_apply, Matrix.one_apply, e]
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · refine Units.ext ?_
    simp only [TensorProductLifting.tw, Units.val_mul, hr.1 a ha b hb, d.1 a ha b hb, sc]
    simp [mul_assoc, mul_comm, mul_left_comm, smul_smul]
  · refine ((continuous_fst.matrix_mul continuous_snd).comp_continuousOn (ContinuousOn.prodMk d.2 hr.2)).congr fun g _ => ?_
    simp [TensorProductLifting.tw, gen]
end TotallyRealModularity.H.i
end
end
section
open scoped Matrix Pointwise Topology Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PadicHodge PH WeilDeligneTheory WeilDeligneTheory.A
open PolarisedDeformation (eta)
open TotallyRealModularity.SerreNebentypus (eQ)
noncomputable section
namespace TotallyRealModularity.H.i
variable {l : ℕ} [Fact l.Prime]
local instance : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl
def ew (w : G → ℤ_[l]ˣ) (g : G) : (Ol l)ˣ := integralCyclotomicCharacter₂ l g * Units.map (EllipticTateModule.zO l).toMonoidHom (w g)
end TotallyRealModularity.H.i
end
end
