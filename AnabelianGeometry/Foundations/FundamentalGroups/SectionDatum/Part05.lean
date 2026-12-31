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
def sw (x : PruferNode l 3) : PruferNode l 3 := ![-(x 0 + x 1 + x 2), x 1, x 2]
end D
def P0 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) ψ p (θ : PruferGroup l) (f : PruferNode l 1 → ℂ_[l]), PeriodModuleDatum E ψ p → HasGrowthOrder E (fr θ) f →
  (∀ x, 1 ≤ fr (x 0) + fr θ → f x = 0) → ∃ g, HasGrowthOrder E 0 g ∧ ∀ x, f x = g x * p ![x 0, θ]
def HE : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (ι : Qb →+* ℂ_[l]), (∀ y, ι (e y) = E.1 y) → ∀ (X : F4 E e) U, IsRelativeHomologyAction E e X U → ∀ k j s, Emb ι k j s → H1 fun σ => U (s σ)
def SL : Prop := ∀ (l : ℕ) [Fact l.Prime] (n : Type) [Fintype n] [DecidableEq n] (k : FinitePadicSubfield l) (U : Au l → Matrix n n ℂ_[l]) (Θ : Matrix n n ℂ_[l]),
  Coc k U → IsSen U Θ → ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ U' Θ', Coc k U' → IsSen U' Θ' →
    (∀ σ, IsIsometryFixingField k σ → EntriesNormLe₁₆ (U' σ - U σ) δ) → EntriesNormLe₁₆ (Θ' - Θ) ε
def Dn : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Qb →+* ℂ_[l]), DenseRange ι ∧ (∀ k : FinitePadicSubfield l, ∃ c, k.1 = ℚ_[l]⟮ι c⟯) ∧
  ∀ (k : FinitePadicSubfield l) (g : Qb ≃+* Qb), (∀ c, ι c ∈ k.1 → g c = c) → ∃ σ, IsIsometryFixingField k σ ∧ ∀ c, σ (ι c) = ι (g c)
def Mv : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (ι : Qb →+* ℂ_[l]), (∀ y, ι (e y) = E.1 y) → ∀ (X : F4 E e) U, IsRelativeHomologyAction E e X U →
  ∃ (m : TripodTowerAut l) (ρ : PruferNode l 2 → MarkedLineTower l a3), m (tM l a3) = (tM l a3)⁻¹ ∧ (∀ c, m (cM l a3 c) = cM l a3 c) ∧ Rts (q3 l) ρ ∧
    ∀ x, x 0 ≠ 0 → x 0 + x 1 + x 2 ≠ 0 → ∃ C : Matrix (Fin 2) (Fin 2) ℂ_[l], IsUnit C ∧ (∀ i j, IsAlgebraic ℚ_[l] (C i j)) ∧
      ∀ π σ κ, Iso σ → TripodAutLiesOver ι π σ → IsKummerCharacter₄ e ρ π κ →
        E.1 (κ ![x 2, 0]) • (U (m * π * m⁻¹) (sw x) * C.map σ) = C * U π x
end PadicSections.G.SectionDatumSenTheory
