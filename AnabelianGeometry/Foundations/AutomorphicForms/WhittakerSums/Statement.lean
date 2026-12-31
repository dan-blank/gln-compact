import Mathlib
import AnabelianGeometry.Foundations.Adeles.FunctionFieldIdeles.DivisorsAndWeilDifferentials

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

structure AD (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] where
  p : ℕ
  v : Valuation (PadicAlgCl l) NNReal
  g : ℤ
  K0 : B.HDiv ka K
  om : (B.HPlace ka K → K) →ₗ[ka] ka
  ψ : AddChar ka (PadicAlgCl l)
  pi : B.HPlace ka K → Kˣ
  x0 : B.HPlace ka K
  la : B.HDiv ka K → PadicAlgCl l

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

variable (ka) in
def dvF (a : K) : B.HDiv ka K :=
  if h : ∃ D : B.HDiv ka K, B.IsDivOf ka K a D then h.choose else 0

def ideleComponentFamily (x : Ide ka K) : B.HPlace ka K → K := fun V => ((x : B.HPlace ka K → Kˣ) V : K)

def WhittakerSum (d : AD l ka K) (D : B.HDiv ka K) (ξ : B.HPlace ka K → K) : PadicAlgCl l :=
  (Nat.card ka : PadicAlgCl l) ^ (-(2 * d.g - 2 - D.deg)) *
    ∑ᶠ (a : K) (_ : a ∈ B.LSp (d.K0 - D) ∧ a ≠ 0), d.la (dvF ka a + d.K0 - D) * d.ψ (d.om (a • ξ))

def ballTriangularMatrix (d : AD l ka K) (D : B.HDiv ka K) (ξ : B.HPlace ka K → K) (V : B.HPlace ka K) :
    Matrix (Fin 2) (Fin 2) K :=
  !![(d.pi V : K) ^ (-(D V)), ξ V; 0, 1]

def ballTriangularMatrixInv (d : AD l ka K) (D : B.HDiv ka K) (ξ : B.HPlace ka K → K) (V : B.HPlace ka K) :
    Matrix (Fin 2) (Fin 2) K :=
  !![(d.pi V : K) ^ (D V), -((d.pi V : K) ^ (D V) * ξ V); 0, 1]

def IsIntegralUnitDetAtPlace (V : B.HPlace ka K) (M : Matrix (Fin 2) (Fin 2) K) : Prop :=
  (∀ i j, M i j ∈ V.1) ∧ V.1.valuation M.det = 1

def Rel (d : AD l ka K) (ga : Matrix (Fin 2) (Fin 2) K) (D : B.HDiv ka K)
    (ξ : B.HPlace ka K → K) (D' : B.HDiv ka K) (ξ' : B.HPlace ka K → K) : Prop :=
  ∀ V : B.HPlace ka K, ∃ c : Kˣ, IsIntegralUnitDetAtPlace V ((c : K) • (ballTriangularMatrixInv d D' ξ' V * ga * ballTriangularMatrix d D ξ V))

def IsRep (D : B.HDiv ka K) (R : Finset (B.HPlace ka K → K)) : Prop :=
  (∀ ξ ∈ R, ξ ∈ PadicSections.K.RepartitionSpace ka K) ∧ ∀ ξ ∈ PadicSections.K.RepartitionSpace ka K,
    ∃! ρ, ρ ∈ R ∧ ∃ f : K, ξ - ρ - PadicSections.K.PrincipalRepartition ka f ∈ PadicSections.K.RrA D

end FunctionFieldLFunctionRoots
end G
end PadicSections
