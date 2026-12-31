import AbelianVarieties.PadicPeriodBound.GradedLattices.GradedLatticeStatements
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Parts.Rows

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundGradedLattices
open AbcFoundations HCone HeightLimitLattices
universe u v
open Setup
section
variable {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] {S : Setup R Kd} {A : Arith} {s ρ t : ℕ}

structure Long (D : Rd S s) (ρ : ℕ) where
  l : ℕ
  I : ℕ → ℕ
  n : ℕ → ℕ
  z : Rd.Fm S ρ
  two : 2 ≤ l
  pos : 0 < ρ
  pow : ∀ j, S.P₀ j = l ^ I j
  good : D.Good z
  n_ge : ∀ j, S.LevelLogScale j ^ 4 ≤ n j
  few : Tendsto (fun j => n j * S.H₀ j / (S.Pm j).card) S.U (𝓝 0)
namespace Long
variable {D : Rd S s} (Λ : Long D ρ)
def Same (z : Rd.Fm S ρ) : Prop := D.Good z ∧ ∀ᶠ j in (S.U : Filter ℕ),
  Submodule.span (ZMod (S.N j)) (Set.range (z j)) = Submodule.span (ZMod (S.N j)) (Set.range (Λ.z j))
open Classical in
structure Laws (Pl : Plain S) (d : Pl.Y → Pl.Y → ℝ) : Prop where
  near : ∀ z (k : Fin ρ) (f : ∀ j, R → ZMod (S.N j)), Λ.Same z → (∀ᶠ j in (S.U : Filter ℕ), ∃ a : Fin ρ → ZMod (S.N j),
    f j = z j k + ∑ k', (Λ.l * a k') • z j k') → d (Pl.pt (D.hi f)) (D.Fk Pl z k) = 0
  flat : ∀ z {ι : Type} [Fintype ι] {Γ : ι → S.LevelPrimeIndex → Type} [∀ k i, Fintype (Γ k i)] (f : ∀ k i, S.RowsResiduesBoxes i → Γ k i) (c : ι → ℝ),
    Λ.Same z → (∀ ε > 0, ∀ᶠ i in S.F, IsNearUniform ε fun ω => ((fun k => f k i ω),
      Set.rangeFactorization (fun (Z : R → ZMod (S.N i.1)) k => z i.1 k ⬝ᵥ Z) ω.2.1)) →
    (∀ k, Tendsto (fun i => Real.log (card (Γ k i)) / S.LevelLogScale i.1) S.F (𝓝 (c k))) →
    ∃ C, IsClosedUnderAddSmul C ∧ (∀ J : Set ι, Pl.pt (fun i => Setoid.ker fun ω (k : J) => f k i ω) ∈ C) ∧ Pl.pt (D.lo z 0) ∈ C ∧
      (∀ k, D.Fk Pl z k ∈ C) ∧ ∀ x ∈ C, ∀ y ∈ C, d x y = dist x y
end Long

structure Pre (S : Setup R Kd) : Type 1 where
  Pl : Plain S
  d : Pl.Y → Pl.Y → ℝ
  St : ∀ j, Set (S.G j)
  n : ℕ → ℕ
  y : Pl.Y
  h : ℕ → S.IntegralAffineSequences
  nb : ℕ → ℕ
abbrev Pre.src (P : Pre S) : Src S.reg :=
  { X := P.Pl.Y, K := P.Pl.K, mv := P.Pl.mv, d := P.d, St := P.St, y := P.y, k := fun w => dg (P.h w)
    t := fun w j => S.τ j (P.h w j).1, nb := P.nb }
structure Arena (A : Arith) (S : Setup R Kd) extends Pre S where
  X : Ext S.reg
  up : Upper A X toPre.src n
namespace Arena
variable (Ar : Arena A S)
abbrev W := Ar.up.W
abbrev Sight := Ar.X.reg.tower.Sight
variable {Ar} {V : Ar.Sight}
end Arena
open Arena
variable {Ar : Arena A S} {V : Ar.Sight}
variable (D : Rd S s)
variable {D}
end

end PeriodBoundGradedLattices
