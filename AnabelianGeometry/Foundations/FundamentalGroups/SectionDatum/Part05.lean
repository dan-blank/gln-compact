import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.PeriodModule
noncomputable section
open Classical Matrix Filter IntermediateField
namespace PadicSections.G.SectionDatumSenTheory
open PadicSections.G.HR
section D
variable {l : ℕ} [Fact l.Prime] (ι : Qb →+* ℂ_[l]) (k : FinitePadicSubfield l)
structure Pc where
  W : ValuationSubring (MarkedLineTower l a3)
  f : W →+* ℂ_[l]
  loc : IsLocalHom f
  cst : ∀ c, ∃ h : cM l a3 c ∈ W, f ⟨_, h⟩ = ι c
def Kq {ι : Qb →+* ℂ_[l]} (P P' : Pc ι) (π : TripodTowerAut l) (σ : Au l) : Prop :=
  (∀ z, π z ∈ P'.W ↔ z ∈ P.W) ∧ ∀ (z : P.W) (z' : P'.W), z'.1 = π z.1 → P'.f z' = σ (P.f z)
def IsPt (s : Au l → TripodTowerAut l) : Prop := ∃ P : Pc ι, ∀ σ, IsIsometryFixingField k σ → Kq P P (s σ) σ
def Emb (j : RatFuncAlgebraicClosure₄ →+* ℂ_[l]) (s : Au l → TripodTowerAut l) : Prop := (∀ c, j (cO c) = ι c) ∧ j xO ∈ k.1 ∧
  ∀ σ, IsIsometryFixingField k σ → ∀ z : MarkedLineTower l a3, j (s σ z) = σ (j z)
def H1 (U : Fam l 3) : Prop := ∀ x, ¬ Wall x → (sm x < 1 → HasPureHodgeTateWeight (fun σ => U σ x) 0) ∧ (2 < sm x → HasPureHodgeTateWeight (fun σ => U σ x) (-1))
end D
def P0 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) ψ p (θ : PruferGroup l) (f : PruferNode l 1 → ℂ_[l]), PeriodModuleDatum E ψ p → HasGrowthOrder E (fr θ) f →
  (∀ x, 1 ≤ fr (x 0) + fr θ → f x = 0) → ∃ g, HasGrowthOrder E 0 g ∧ ∀ x, f x = g x * p ![x 0, θ]
def HE : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (ι : Qb →+* ℂ_[l]), (∀ y, ι (e y) = E.1 y) → ∀ (X : F4 E e) U, IsRelativeHomologyAction E e X U → ∀ k j s, Emb ι k j s → H1 fun σ => U (s σ)
end PadicSections.G.SectionDatumSenTheory
