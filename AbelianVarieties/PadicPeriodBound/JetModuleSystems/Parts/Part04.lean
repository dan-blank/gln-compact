import AbelianVarieties.PadicPeriodBound.JetModuleSystems.Levels.ReadingTruncation
import AbelianVarieties.PadicPeriodBound.JetModuleSystems.PolynomialValues.TruncatedPolynomials

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MumfordTateTateForms.AH
open JetTheory (NameSampleSpace Ren coord iv nm FZ finsetBoxSum sN Loc)
open MumfordTateTateForms.V (UniversalCover₂)
open MumfordTateTateForms.N (mx)
open PeriodBoundJetGap (Fld)

def atZ {V R ι ν : Type} [CommRing R] [Fintype ν] [DecidableEq ν] (ψ : MvPolynomial V ℤ →+* Matrix ν ν R) (θ : Matrix ι ι (MvPolynomial V ℤ)) :
    Matrix (ι × ν) (ι × ν) R := fun y z => ψ (θ y.1 z.1) y.2 z.2
section
variable {b : Base} {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} (S : Sys W b k)
  {V : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] {ι : ExponentialSizeIndexSets b}
def Uni (e : ∀ j, V j → ℕ) (θ : Mat (fun j => MvPolynomial (V j) ℤ) ι ι) (x : S.X ι) : Prop :=
  ∃ (n : ∀ j, V j → ℕ) (μ : ExponentialSizeIndexSets b) (en : ∀ j, μ.ι j ≃ ExponentBox₅ (n j)) (t : Mat k (ι.mul μ) (ι.mul μ)), Tendsto (fun j => ∑ v, (e j v : ℝ) / n j v) b.U (𝓝 0) ∧
    (∀ᶠ j in (b.U : Filter ℕ), ∀ y z, t j y z = ((θ j y.1 z.1 * .monomial (mon (en j z.2)) 1).coeff (mon (en j y.2)) : ℤ)) ∧ IsQuasiIsomorphism₂ t ∧ S.op t (S.cp 1 x) = S.cp 1 x
end
def SpecStmt : Prop := ∀ {b : Base} {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} (S : Sys W b k)
  {V : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] {ι ν : ExponentialSizeIndexSets b} (e : ∀ j, V j → ℕ) θ (x : S.X ι)
  (ψ : ∀ j, MvPolynomial (V j) ℤ →+* Matrix (ν.ι j) (ν.ι j) (k j)), Uni S e θ x →
  (∀ᶠ j in (b.U : Filter ℕ), ∀ v, (∀ y z, (θ j y z).degreeOf v ≤ e j v) ∨ ψ j (.X v) ^ e j v = 0) →
  IsQuasiIsomorphism₂ (ι := ι.mul ν) (κ := ι.mul ν) (fun j => atZ (ψ j) (θ j)) → S.op (κ := ι.mul ν) (fun j => atZ (ψ j) (θ j)) (S.cp 1 x) = S.cp 1 x
variable {m n k l : ℕ} {Δ : Fam m n k} {A : Arith} {T : Δ.Tower l} {x : UniversalCover₂ Δ.x}
namespace Cx
variable (c : Cx A T x)
abbrev wb (r j : ℕ) : ℝ := c.Q j ^ r * c.sc 4 j
variable {c} {ι : ExponentialSizeIndexSets c.b} {σ : Type} [Fintype σ]
variable (v : Win c.F)
variable (c)
end Cx
open Cx
end JetModuleSystems.S
