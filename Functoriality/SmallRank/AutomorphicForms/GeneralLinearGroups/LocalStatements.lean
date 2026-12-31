import Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.GlobalStatements
import Functoriality.SmallRank.PadicGroups.LocalLanglands.HarrisTaylorStatement
import Functoriality.SmallRank.AutomorphicForms.Definitions.HypothesisBundles
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped Pointwise Classical
noncomputable section
namespace AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
def RankinSelbergLFactorExists : Prop := ∀ (x : Pt) (n m : ℕ) (ρ : Rp (GLv (Fin n) x.v)) (ρ' : Rp (GLv (Fin m) x.v)) ψ,
  0 < n → 0 < m → ρ.Good → ρ'.Good → GoodPsi x ψ → Generic ρ ψ → Generic ρ' ψ → ∃ P, LF ρ ρ' ψ P
section seg
variable {K : Type} [Field K] [NumberField K] {v : AdelicSymplecticBasics.Pl K} {n : ℕ}
structure Sg (v : AdelicSymplecticBasics.Pl K) where
  m : ℕ
  σ : Rp (GLv (Fin m) v)
  k : ℕ
  sc : SC σ
def Sg.Mem (Δ : Sg v) (d : ℕ) (τ : Rp (GLv (Fin d) v)) : Prop :=
  ∃ (e : Fin d ≃ Fin Δ.m) (i : ℕ), i ≤ Δ.k ∧ IsIsomorphicRep (reidx e (Δ.σ.tw (i - Δ.k / 2))) τ
def Sg.Sub (Δ Δ' : Sg v) : Prop := ∀ d τ, Δ.Mem d τ → Δ'.Mem d τ
def Sg.Linked (Δ Δ' : Sg v) : Prop :=
  ¬ Δ.Sub Δ' ∧ ¬ Δ'.Sub Δ ∧ ∃ Δ'' : Sg v, ∀ d τ, Δ''.Mem d τ ↔ Δ.Mem d τ ∨ Δ'.Mem d τ
def IsSegmentQuotientFamily (β : SymplecticTransfer.Blocks n) (π : ∀ i, Rp (GLv (β.B i) v)) (Δ : Fin β.r → Sg v) : Prop :=
  ∀ i, IsSeg (Δ i).σ (Δ i).k (reindexToFin (π i))
end seg
def GenericEqUnlinkedSegmentProduct : Prop := ∀ (x : Pt) (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)) ψ, 0 < n → ρ.Good → GoodPsi x ψ → Generic ρ ψ →
  ∃ (β : SymplecticTransfer.Blocks n) (π : _) (Δ : _), IsSegmentQuotientFamily β π Δ ∧ (∀ i j, ¬ (Δ i).Linked (Δ j)) ∧ IsIsomorphicRep (parabolicProduct β π) ρ
def BoundTowardsRamanujanFinitePlaces : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)) (v : AdelicSymplecticBasics.Pl K),
  0 < n → π.Unitary → ∃ (𝔣 : SymplecticTransfer.Fam n v) (s : Fin 𝔣.β.r → ℝ), Antitone s ∧
    Quo (𝔣.InducedFamilySpace fun i => s i) (π.loc v) ∧ ∀ i, |s i| ≤ 1 / 2 - 1 / ((n : ℝ) ^ 2 + 1)
def WLiftH {k k' : Fld} [NumberField k] [NumberField k'] {n m r : ℕ} (π : Cusp k (Fin n))
    (Pi : Fin r → Cusp k' (Fin m)) : Prop := ∃ B : Finset ℕ, ∀ P hP, Off B P →
  ∃ (t : Fin n → ℂ) (t' : Fin r → Fin m → ℂ), HeckeM (π.loc (ptk k P hP).v) t ∧
    (∀ j, HeckeM ((Pi j).loc (ptk k' P hP).v) (t' j)) ∧ (ms t).map (· ^ relativeResidueDegree₂ k k' P) = ∑ j, ms (t' j)
end AutomorphicRepresentationsGL
end
end
