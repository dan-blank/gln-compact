import Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Functoriality.SmallRank.Statements.AutomorphicRepresentations.CuspForms
import Functoriality.SmallRank.AutomorphicForms.FourierExpansion.SatakeBound
import Functoriality.SmallRank.AutomorphicForms.FlathGeneralLinear.Main
import Functoriality.SmallRank.HarmonicAnalysis.WeilRepresentation.StandardCharacter
import Functoriality.SmallRank.Adeles.ReductionTheory.ProductFormulaRings
import Functoriality.SmallRank.AutomorphicForms.GenuineSections.WhittakerDecay
import Functoriality.SmallRank.AutomorphicForms.GenuineSections.FinitenessAndBounds
import Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
open NumberField IsDedekindDomain Matrix Filter
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.Red
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep mem_parabolicInducedSpace)
open PiTensorProduct
open SymmetricPowerDeduction.Loc
open WeilDeligneTheory hiding shift
open SymplecticTransfer hiding IndS dualP
open Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp
variable {n : ℕ}
section
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {ψ : AddChar (AdelicSymplecticBasics.Fv F v) Circle}
theorem gen_iff {ρ : Rp (GLv (Fin n) v)} : Generic ρ ψ ↔ ∃ Λ : ρ.Y →ₗ[ℂ] ℂ, Λ ≠ 0 ∧
    ∀ u, UniT u → ∀ y, Λ (ρ.π u y) = (ψ (supA u.val) : ℂ) * Λ y :=
  ⟨fun ⟨_, ⟨Λ, h, y, e⟩, h0⟩ => ⟨Λ, by rintro rfl; exact h0 e, h⟩, fun ⟨Λ, h0, h⟩ =>
    let ⟨y, hy⟩ := DFunLike.ne_iff.1 h0
    ⟨_, ⟨Λ, h, y, rfl⟩, fun e => hy (by simpa using congrFun e 1)⟩⟩
theorem gen_iso {ρ ρ' : Rp (GLv (Fin n) v)} : IsIsomorphicRep ρ ρ' → Generic ρ' ψ → Generic ρ ψ := fun ⟨e, he⟩ h =>
  let ⟨Λ, a, b⟩ := gen_iff.1 h
  gen_iff.2 ⟨Λ ∘ₗ e.toLinearMap, fun z => a (LinearMap.ext fun y => by simpa using LinearMap.congr_fun z (e.symm y)),
    fun u hu y => by simp [he, b u hu]⟩
theorem gen_tw {ρ : Rp (GLv (Fin n) v)} {z} : Generic (ρ.tw z) ψ ↔ Generic ρ ψ := by
  rw [gen_iff, gen_iff]
  refine exists_congr fun Λ => and_congr_right fun _ => forall₂_congr fun u hu => ?_
  have : (ρ.tw z).π u = ρ.π u := by
    show (‖u.val.det‖ : ℂ) ^ z • ρ.π u = _
    rw [det_of_isUpperTriangular fun a b l => (hu a b l.le).trans (one_apply_ne l.ne'),
      Finset.prod_eq_one fun a _ => by simpa using hu a a le_rfl]; simp
  rw [this]; rfl
end
section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (AdelicSymplecticBasics.Pl F)}
theorem gl_ext {a b : GL (Fin n) (SymplecticTransfer.Af F S0)}
    (h : ∀ v, GeneralLinearGroup.map (finiteAdeleEval v) a = GeneralLinearGroup.map (finiteAdeleEval v) b) : a = b :=
  Units.ext (Matrix.ext fun i j => finiteAdelesAway_ext fun v => congrArg (·.val i j) (h v))
end
end AutomorphicRepresentationsGL.Red
