module

public import AbcConjecture.Foundations.WittJets.LengthDimension.JointLaws
public import AbcConjecture.Foundations.WittJets.LengthDimension.BlockMonomialAction
public import AbcConjecture.Foundations.WittJets.Definitions.Word

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.AutomorphicFormDictionary
open FiniteLengthSystem PP
open HCone AbcFoundations.JetTheory
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {n : ℕ} {ζ : Heights.Comb W n} {κ : ℝ}

private def varOf (n : ℕ) : Blk n → WittJets.WittPolynomials.Var (WittJets.WittPolynomials.sevenTowerDepth n)
  | none => WittJets.WittPolynomials.vO n
  | some q => WittJets.WittPolynomials.towerCoordinate q

private theorem varOf_val (β : Blk n) : (varOf n β).1 = (β.l, β.j) := by cases β <;> rfl

private theorem varOf_bijective (n : ℕ) : Function.Bijective (varOf n) := by
  constructor
  · intro β β' h
    have h' : (β.l, β.j) = (β'.l, β'.j) := by rw [← varOf_val, ← varOf_val, h]
    obtain ⟨hl, hj⟩ := Prod.mk.inj h'
    rcases β with _ | ⟨l, j⟩ <;> rcases β' with _ | ⟨l', j'⟩
    · rfl
    · exact absurd hl.symm (Fin.castSucc_lt_last l').ne
    · exact absurd hl (Fin.castSucc_lt_last l).ne
    · exact congrArg some (Prod.ext (Fin.castSucc_injective _ hl) (Fin.ext hj))
  · rintro ⟨⟨l, j⟩, hj⟩
    induction l using Fin.lastCases with
    | last =>
      have : j = 0 := by simpa [WittJets.WittPolynomials.sevenTowerDepth] using hj
      subst this
      exact ⟨none, rfl⟩
    | cast l =>
      have hl : l.castSucc ≠ (6 : Fin 7) := (Fin.castSucc_lt_last l).ne
      exact ⟨some (l, ⟨j, by simpa [WittJets.WittPolynomials.sevenTowerDepth, hl] using hj⟩), rfl⟩

theorem exists_eqv (n : ℕ) : ∃ e : WittJets.WittPolynomials.Var (WittJets.WittPolynomials.sevenTowerDepth n) ≃ Blk n, ∀ β, (e β).l = β.1.1 ∧ (e β).j = β.1.2 := by
  refine ⟨(Equiv.ofBijective _ (varOf_bijective n)).symm, fun β => ?_⟩
  obtain ⟨β, rfl⟩ := (varOf_bijective n).2 β
  rw [Equiv.ofBijective_symm_apply_apply, varOf_val]
  exact ⟨rfl, rfl⟩
def eqv (n : ℕ) : WittJets.WittPolynomials.Var (WittJets.WittPolynomials.sevenTowerDepth n) ≃ Blk n := (exists_eqv n).choose
def nmV (E : BlockName₂ n → NameSampleSpace → ZMod (p ^ n)) : WittJets.WittPolynomials.Var (WittJets.WittPolynomials.sevenTowerDepth n) × Bool → NameSampleSpace → ZMod (p ^ n) :=
  fun q => E (eqv n q.1, q.2)

variable {E : BlockName₂ n → NameSampleSpace → ZMod (p ^ n)} (d : Dat ζ κ (blockOrder₂ (WittJets.WittPolynomials.sevenTowerDepth n)) (nmV E)) (σ : ℝ)
variable {σ} {s : Scale} {P : Par} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N)
include hA hN hΔ
end AbcFoundations.WittJets.AutomorphicFormDictionary
