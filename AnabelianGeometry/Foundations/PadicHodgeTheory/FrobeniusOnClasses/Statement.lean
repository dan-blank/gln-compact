import Mathlib
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusLifts.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def TiltClassFrobenius : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (U : TiltedModelCover X Y),
  ∃ Fq : U.C.toCe.Q →+ U.C.toCe.Q, (∀ j y, ‖y‖ < 1 → Fq (U.C.toCe.cl (U.C.pt j y)) = U.C.toCe.cl (U.C.pt j (y ^ l ^ (2 * f)))) ∧
    ∀ z n, ((U.ψ (S.V.π z)).1 n).1 = Fq ((U.ψ z).1 n).1
theorem smul_succ_eq_of_mem_system {l : ℕ} {N : Type} [AddCommGroup N] (x : ℕ → N) (hx : x ∈ CompatibleDivisionSequences l N) (n : ℕ) : l • x (n + 1) = x n := by
  have h := congrFun (AddMonoidHom.mem_ker.1 hx) n
  simp only [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply, Pi.sub_apply, Pi.smul_apply,
    LinearMap.toAddMonoidHom_coe, LinearMap.funLeft_apply, Pi.zero_apply, sub_eq_zero] at h
  exact h

theorem eq_pow_smul_of_mem_system {l : ℕ} {N : Type} [AddCommGroup N] (x : ℕ → N) (hx : x ∈ CompatibleDivisionSequences l N) (n c : ℕ) : x n = l ^ c • x (n + c) := by
  induction c with
  | zero => simp
  | succ c ih => rw [ih, ← smul_succ_eq_of_mem_system x hx (n + c), smul_smul, ← pow_succ]; rfl

end PadicSections.G.LocalCurveModels
