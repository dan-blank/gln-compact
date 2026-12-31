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
def PolC (h : S.AC) : Prop := S.Pol (fun j (p : Bool × R × (R ⊕ S.C j)) =>
  Sum.elim ((if p.1 then h j else (h j)⁻¹).1.a p.2.1) ((if p.1 then h j else (h j)⁻¹).1.b p.2.1) p.2.2)
def cx (h : S.IntegralAffineSequences) : S.AC := fun j => Units.map (Aff.map (Int.castRingHom ℂ)) (h j)
def gl (S : Setup R Kd) (a : (Matrix R R ℂ)ˣ) : S.AC := fun _ => Units.map Aff.lin a
def addRow {C F : Type} [CommRing F] (r : R) (ψ : R → F) : (Aff R C F)ˣ :=
  Aff.nil (vecMulVec (Pi.single r 1) (Function.update ψ r 0)) (by
    ext i k; simp [Matrix.mul_apply, vecMulVec_apply, Pi.single_apply])
def kap (R₁ : Set R) (ν : ℕ → R → ℕ) : S.Var := fun i => Setoid.ker fun w (r : R₁) =>
  (w.1 r - ((w.2.1 r).val : ZMod _), (w.2.1 r).val / ν i.1 r)
def cl (S : Setup R Kd) (k : Kd) (a j : ℕ) : S.C j := (k, Fin.ofNat _ a)
open Classical in
def trc (x : ℕ → R → ℤ) (k : Kd) (a : ℕ) : S.IntegralAffineSequences := fun j => Aff.tr (vecMulVec (x j) (Pi.single (S.cl k a j) 1))
end Setup
open Setup
section
variable {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] {S : Setup R Kd} {A : Arith}
def Plain.m (Pl : Plain S) (k : ∀ j, S.G j) (h : S.IntegralAffineSequences) : Pl.Y → Pl.Y := Pl.mv k fun j => S.τ j (h j).1
abbrev Arena.Lk (Ar : Arena A S) (V : S.reg.tower.Sight) := Look (R := S.reg) Ar.W V Ar.Pl.K Ar.io Ar.Pl.mv
variable {Ar : Arena A S} {V : S.reg.tower.Sight}
def Arena.sub (Lk : Ar.Lk V) (k : ∀ j, V.P j → S.G j) (h : S.AC) : Lk.Y → Lk.Y :=
  Lk.act fun j p => kr ℂ (k j p) (S.τ j (h j).1)
def Arena.both (Lk : Ar.Lk V) (h : S.IntegralAffineSequences) : Lk.Y → Lk.Y := Arena.sub Lk (fun j _ => dg h j) (cx h)
def Arena.c (Lk : Ar.Lk V) (Y : S.Var) : Lk.Y := Lk.φ.fam fun _ => Ar.Pl.pt Y
def ShFix (Pl : Plain S) (y : Pl.Y) (r r' : R) : Prop :=
  ∀ (e : r ≠ r') (c : ℕ → ℤ), S.Pol (fun j (_ : Unit) => c j) → Pl.m 1 (fun j => Aff.sh e (c j)) y = y
open Arena
structure SubLaws (Lk : Ar.Lk V) : Prop where
  tame : ∀ (k : ∀ j, V.P j → S.G j) h, PolC h → Tower.Sight.Tame (S := V) fun j p => kr ℂ (k j p) (S.τ j (h j).1)
  pol : (∀ h ∈ S.BoundedTranslationShearSubgroup, PolC (cx h)) ∧ (∀ a, PolC (S.gl a)) ∧ (∀ r ψ, PolC (S := S) fun _ => addRow r ψ) ∧
    ∀ h h' : S.AC, PolC h → PolC h' → PolC (h * h') ∧ PolC h⁻¹
  el : ∀ (a : ℕ → Matrix R R ℤ) (R₂ : Set R) (e : ∀ j, a j * a j = 0), S.Pol (fun j (p : R × R) => a j p.1 p.2) →
    (∀ j r r', a j r r' ≠ 0 → r ∈ R₂ ∧ r' ∉ R₂) → (fun j => Aff.nil (a j) (e j)) ∈ S.BoundedTranslationShearSubgroup
  iso : ∀ k h, PolC h → Iso (sub Lk k h)
  one : ∀ y, sub Lk 1 1 y = y
  mul : ∀ k k' h h', PolC h → PolC h' → ∀ y, sub Lk (k * k') (h * h') y = sub Lk k' h' (sub Lk k h y)
  fam : ∀ (k : ∀ j, V.P j → S.G j), ∀ h ∈ S.BoundedTranslationShearSubgroup, ∀ y, Lk.φ.In y → Lk.φ.In (fun p => Ar.Pl.m (fun j => k j (p j)) h (y p)) ∧
    sub Lk k (cx h) (Lk.φ.fam y) = Lk.φ.fam fun p => Ar.Pl.m (fun j => k j (p j)) h (y p)
  row : ∀ y r (ψ : R → ℂ), Lk.φ.In y → (∀ p r', ψ r' ≠ 0 → ShFix Ar.Pl (y p) r r') →
    sub Lk 1 (fun _ => addRow r ψ) (Lk.φ.fam y) = Lk.φ.fam y
  sl : ∀ y (R₂ : Set R) (a : (Matrix R R ℂ)ˣ), Lk.φ.In y → (∀ p, ∀ r ∈ R₂, ∀ r' ∈ R₂, ShFix Ar.Pl (y p) r r') → a.1.det = 1 →
    (∀ r r', r ∉ R₂ ∨ r' ∉ R₂ → a.1 r r' = (1 : Matrix R R ℂ) r r') → sub Lk 1 (S.gl a) (Lk.φ.fam y) = Lk.φ.fam y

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
