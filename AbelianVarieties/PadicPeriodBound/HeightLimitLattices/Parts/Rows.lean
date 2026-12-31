import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Atoms.Statement
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.TorsionCongruence.FourierOperatorStatements

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v

def PartsDef24 : Prop := ∀ (Y : Type v) [MetricSpace Y] [Hadamard Y] [HCone Y] (C C' : Set Y), IsClosedUnderAddSmul C → IsClosedUnderAddSmul C' →
  (∀ x ∈ C, ∀ y ∈ C', ip x y = 0) → ∀ x ∈ C, ∀ x' ∈ C, ∀ y ∈ C', ∀ y' ∈ C',
  dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧ ip (x ⊞₂ y) (x' ⊞₂ y') = ip x x' + ip y y' ∧
    (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y')
namespace Setup
variable {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] {S : Setup R Kd} {A : Arith}
abbrev AC (S : Setup R Kd) := ∀ j, (Aff R (S.C j) ℂ)ˣ
def addRow {C F : Type} [CommRing F] (r : R) (ψ : R → F) : (Aff R C F)ˣ :=
  Aff.nil (vecMulVec (Pi.single r 1) (Function.update ψ r 0)) (by
    ext i k; simp [Matrix.mul_apply, vecMulVec_apply, Pi.single_apply])
def kap (R₁ : Set R) (ν : ℕ → R → ℕ) : S.Var := fun i => Setoid.ker fun w (r : R₁) =>
  (w.1 r - ((w.2.1 r).val : ZMod _), (w.2.1 r).val / ν i.1 r)
end Setup
open Setup
section
variable {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] {S : Setup R Kd} {A : Arith}
def Plain.m (Pl : Plain S) (k : ∀ j, S.G j) (h : S.IntegralAffineSequences) : Pl.Y → Pl.Y := Pl.mv k fun j => S.τ j (h j).1
abbrev Arena.Lk (Ar : Arena A S) (V : S.reg.tower.Sight) := Look (R := S.reg) Ar.W V Ar.Pl.K Ar.io Ar.Pl.mv
variable {Ar : Arena A S} {V : S.reg.tower.Sight}
def Arena.sub (Lk : Ar.Lk V) (k : ∀ j, V.P j → S.G j) (h : S.AC) : Lk.Y → Lk.Y :=
  Lk.act fun j p => kr ℂ (k j p) (S.τ j (h j).1)
def Arena.c (Lk : Ar.Lk V) (Y : S.Var) : Lk.Y := Lk.φ.fam fun _ => Ar.Pl.pt Y
open Arena
structure Rd (S : Setup R Kd) (s : ℕ) where
  R₁ : Set R
  Tp : Set R
  sp : Fin 3 ↪ R
  ν : ℕ → R → ℕ
  kd : Fin s ⊕ Fin 3 ↪ Kd
  q : ℕ → ℕ
  I : ℕ
  Nf : ℕ → ℕ
  rows : Tp ⊆ R₁ ∧ sp 0 ∈ R₁ ∧ sp 0 ∉ Tp ∧ sp 1 ∉ R₁ ∧ sp 2 ∉ R₁
  num : ∀ j, S.P₀ j = q j ^ I ∧ S.N j = Nf j * S.P₀ j ∧ (∀ k, S.M j (kd k) = S.N j) ∧
    ∀ r, ν j r ∣ S.N j ∧ (r ∈ Tp → ν j r = S.N j)
namespace Rd
variable {s ρ t : ℕ} (D : Rd S s)
abbrev Fm (S : Setup R Kd) (ρ : ℕ) := ∀ j, Fin ρ → R → ZMod (S.N j)
def On {F : Type} [_root_.Zero F] (x : R → F) : Prop := ∀ r ∉ D.Tp, x r = 0
def Good (z : Fm S ρ) : Prop := ∃ c : ℕ, ∀ᶠ j in (S.U : Filter ℕ), c ∣ D.Nf j ∧ (∀ k, D.On (z j k)) ∧
  ∀ y : Fin ρ → ZMod (S.N j), ∃ Z, ∀ k, z j k ⬝ᵥ Z = c * y k
def κ : S.Var := kap D.R₁ D.ν
def lo (z : Fm S ρ) (b : ℕ) : S.Var := partitionVariable fun j => Setoid.ker fun ω k => (z j k ⬝ᵥ ω.1).val % (D.Nf j * D.q j ^ b)
def hi (f : ∀ j, R → ZMod (S.N j)) : S.Var := partitionVariable fun j => Setoid.ker fun ω => (f j ⬝ᵥ ω.1).val / D.Nf j
def Fk (Pl : Plain S) (z : Fm S ρ) (k : ℕ) : Pl.Y := if h : k < ρ then Pl.pt (D.hi fun j => z j ⟨k, h⟩) else 0
def pad {F : Type} [_root_.Zero F] (ψ : Fin t → F) (k : ℕ) : F := if h : k < t then ψ ⟨k, h⟩ else 0
def Q (Lk : Ar.Lk V) (ψ : Fin t → R → ℂ) : Lk.Y :=
  boxSum (fun k => sub Lk 1 (fun _ => addRow (D.sp 1) (pad ψ k)) (c Lk (atom (D.sp 1) 0))) (t + 1)
end Rd
end

end HeightLimitLattices
