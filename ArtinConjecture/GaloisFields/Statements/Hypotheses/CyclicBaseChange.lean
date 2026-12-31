import Mathlib
import ArtinConjecture.GaloisFields.Families.Statements.Defs
import ArtinConjecture.GaloisFields.Statements.Hypotheses.Compatibility
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section

namespace ArtinGalois.CyclicBaseChangeInputs
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)
open scoped Matrix
section jac
variable {x : LocalCorrespondence.LF} {n : ℕ}
open LocalCorrespondence.LF
def JacquetKernel (σ : LocalCorrespondence.Irr x n) (i : ℕ) : Submodule ℂ σ.V :=
  Submodule.span ℂ {c | ∃ (u : RamanujanSelberg.Blk n i → x.K) (a : σ.V), c = σ.π (RamanujanSelberg.uni u) a - a}
abbrev Jac (σ : LocalCorrespondence.Irr x n) (i : ℕ) : Type := σ.V ⧸ JacquetKernel σ i
def IsLev (i : ℕ) (g : GL (Fin n) x.K) : Prop := ∀ a b : Fin n, (a.val < i ↔ ¬ b.val < i) → g.val a b = 0
def secondBlockDet (i : ℕ) (g : GL (Fin n) x.K) : x.K :=
  (g.val.submatrix (fun j : {a : Fin n // i ≤ a.val} => j.1) (fun j : {a : Fin n // i ≤ a.val} => j.1)).det
def IntegralLeviSubgroup (i : ℕ) : Subgroup (GL (Fin n) x.K) := Subgroup.closure {g | IsLev i g ∧ g ∈ RamanujanSelberg.KO x.v n}
def IsChi (c : ℕ) (ϖ : x.Kˣ) (χ : x.K →*₀ ℂ) : Prop := RamanujanSelberg.Unif x.v ϖ ∧ χ ϖ = 1 ∧
  ∀ u : x.K, Valued.v (u - 1) ≤ Valued.v ((ϖ : x.K) ^ c) → χ u = 1
def JacquetModuleEigenspace (σ : LocalCorrespondence.Irr x n) (i : ℕ) (χ : x.K →*₀ ℂ) : Submodule ℂ (Jac σ i) := Submodule.span ℂ
  {y | ∃ a : σ.V, Submodule.Quotient.mk a = y ∧
    ∀ l ∈ IntegralLeviSubgroup (x := x) (n := n) i, (Submodule.Quotient.mk (σ.π l a) : Jac σ i) = χ (secondBlockDet i l) • Submodule.Quotient.mk a}
def hk (σ : LocalCorrespondence.Irr x n) (i : ℕ) (χ : x.K →*₀ ℂ) (l : GL (Fin n) x.K) (a : σ.V) : Jac σ i :=
  ∑ᶠ h ∈ MulAction.orbit (IntegralLeviSubgroup (x := x) (n := n) i) (l : GL (Fin n) x.K ⧸ IntegralLeviSubgroup (x := x) (n := n) i),
    (χ (secondBlockDet i (Quotient.out h)))⁻¹ • (Submodule.Quotient.mk (σ.π (Quotient.out h) a) : Jac σ i)
def diagonalGL₂ (d : Fin n → x.Kˣ) : GL (Fin n) x.K :=
  ⟨Matrix.diagonal fun a => (d a : x.K), Matrix.diagonal fun a => ((d a)⁻¹ : x.Kˣ), by simp, by simp⟩
def lp (j : ℕ) (ϖ : x.Kˣ) : GL (Fin n) x.K := diagonalGL₂ fun a => if a.val < j then ϖ else 1
def lm (i j : ℕ) (ϖ : x.Kˣ) : GL (Fin n) x.K := diagonalGL₂ fun a => if i ≤ a.val ∧ a.val < i + j then ϖ else 1

structure Dec (V : WD x n) where
  ι : Type
  [fι : Fintype ι]
  U : ι → Submodule ℂ (Fin n → ℂ)
  indep : iSupIndep U
  top : ⨆ s, U s = ⊤
  stab : ∀ s w y, y ∈ U s → V.ρ w *ᵥ y ∈ U s
  stabN : ∀ s y, y ∈ U s → V.N *ᵥ y ∈ U s
  indec : ∀ s (A B : Submodule ℂ (Fin n → ℂ)), (∀ w y, y ∈ A → V.ρ w *ᵥ y ∈ A) → (∀ y, y ∈ A → V.N *ᵥ y ∈ A) →
    (∀ w y, y ∈ B → V.ρ w *ᵥ y ∈ B) → (∀ y, y ∈ B → V.N *ᵥ y ∈ B) → A ⊔ B = U s → A ⊓ B = ⊥ → A = ⊥ ∨ B = ⊥
instance {V : WD x n} (d : Dec V) : Fintype d.ι := d.fι
def Dec.ker {V : WD x n} (d : Dec V) (s : d.ι) (k : ℕ) : Submodule ℂ (Fin n → ℂ) :=
  d.U s ⊓ LinearMap.ker ((V.N ^ k).mulVecLin)
def Mono (ϖ : x.Kˣ) (g : GL (Fin n) x.K) : Prop :=
  ∃ (s : Equiv.Perm (Fin n)) (e : Fin n → ℤ), ∀ a b, g.val a b = if s b = a then ((ϖ ^ e b : x.Kˣ) : x.K) else 0
def J1 (i : ℕ) : Set (GL (Fin n) x.K) :=
  {g | g ∈ RamanujanSelberg.KO x.v n ∧ ∀ a b : Fin n, i ≤ a.val → b.val < i → Valued.v (g.val a b) < 1}
def Bruhat : Prop := ∀ (x : LocalCorrespondence.LF) (n i : ℕ) (ϖ : x.Kˣ), RamanujanSelberg.Unif x.v ϖ → ∀ J J' : Set (GL (Fin n) x.K),
  (J = RamanujanSelberg.KO x.v n ∨ J = J1 i) → (J' = RamanujanSelberg.KO x.v n ∨ J' = J1 i) →
  (∀ g, ∃ y u u', Mono ϖ y ∧ u ∈ J ∧ u' ∈ J' ∧ g = u' * y * u) ∧
  ∀ y y', Mono ϖ y → Mono ϖ y' → ((∃ u u', u ∈ J ∧ u' ∈ J' ∧ y' = u' * y * u) ↔
    ∃ u u', u ∈ J ∧ u' ∈ J' ∧ Mono ϖ u ∧ Mono ϖ u' ∧ y' = u' * y * u)
end jac
end ArtinGalois.CyclicBaseChangeInputs
