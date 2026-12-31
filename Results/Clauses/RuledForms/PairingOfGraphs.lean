import Results.Clauses.RuledForms.IndexInequality
import GaussianModel.Foundations.Ideles.Defs
import GaussianModel.Foundations.Zeros.Energy
import GaussianModel.Foundations.LinearAlgebra.Lattice
import GaussianModel.AllRanks.RestrictionOfScalars.Defs
import GaussianModel.AllRanks.RestrictionOfScalars.Adeles
import GaussianModel.AllRanks.Toric.ConvexPolytopes
import GaussianModel.AllRanks.Toric.MonomialModules

noncomputable section

open NumberField IsDedekindDomain MeasureTheory Set
open scoped NumberField.AdeleRing
open GaussianFoundations (RankLattice)
open GaussianFoundations.Ideles (inorm primeClass level U)
open Grand (Val IsPolytope IsToric Numbers)
open Grand.Toric (lin seg Monomials)

namespace MainClauses.RuledForms

variable {F : Type} [Field F] [NumberField F]

variable (F) in
abbrev Class : Type := GaussianFoundations.Ideles.Class F

namespace Class

def mk (a : 𝔸[F]ˣ) : Class F := QuotientGroup.mk a

def rep (h : Class F) : 𝔸[F]ˣ := Quotient.out h

def module (h : Class F) : ℝ := Real.exp (-GaussianFoundations.Ideles.pos h)

open Classical in
def ofLocal (v : Place F) (u : v.Completion) : Class F :=
  if hu : u = 0 then 1 else mk (v.idele (Units.mk0 u hu))

end Class

def theta (φ : 𝔸[F] → ℝ) (h : Class F) : ℝ := thetaSum φ h.rep

variable (F) in
inductive Point : Type
  | graph (h : Class F)
  | fibre (v : Place F)
  | cofibre (v : Place F)
  | corner (v w : Place F) (hvw : v ≠ w) (s : ℝ) (hs : 0 < s)
  | crossing (v : Place F) (h : Class F) (γ : v.Completion) (κ : ℝ) (hκ : 0 < κ)

def crossingSlope (v : Place F) (h : Class F) (γ : v.Completion) (κ : ℝ) : ℝ :=
  v.kernel γ κ 0 / h.module

open Classical in
def Point.z (v : Place F) : Point F → ℝ
  | .graph _ => 0
  | .fibre w => if w = v then 1 else 0
  | .cofibre _ => 0
  | .corner w _ _ _ _ => if w = v then 1 else 0
  | .crossing w _ _ _ _ => if w = v then 1 else 0

open Classical in
def Point.dualFibreCoeff (v : Place F) : Point F → ℝ
  | .graph _ => 0
  | .fibre _ => 0
  | .cofibre w => if w = v then 1 else 0
  | .corner _ w _ s _ => if w = v then s else 0
  | .crossing w h γ κ _ => if w = v then crossingSlope w h γ κ else 0

variable (F) in
structure Data where
  ψ : Class F → ℝ
  a : Place F → ℝ
  a' : Place F → ℝ

namespace Data

def of (D : Point F → ℝ) : Data F :=
  ⟨fun h => D (.graph h), fun v => D (.fibre v), fun v => D (.cofibre v)⟩

def extend (d : Data F) : Point F → ℝ
  | .graph h => d.ψ h
  | .fibre v => d.a v
  | .cofibre v => d.a' v
  | .corner v w _ s _ => d.a v + s * d.a' w
  | .crossing v h γ κ _ =>
    d.a v + crossingSlope v h γ κ * d.a' v
      + ∫ u, d.ψ (h * Class.ofLocal v u) * v.kernel γ κ u ∂v.localAdditiveHaarMeasure

end Data

section Toric

variable {V : Type} [AddCommGroup V]

open Classical in
def toVal (g : V → ℝ) : Val V :=
  if hg : ∀ φ φ', g (φ + φ') = g φ + g φ' then AddMonoidHom.mk' g hg else 0

end Toric

variable (F) in
structure Exponents (V : Type) [AddCommGroup V] where
  toFun : V → 𝔸[F] → ℝ
  mirror : V →+ V
  act : 𝔸[F]ˣ → V →+ V

namespace Exponents

variable {V : Type} [AddCommGroup V] (X : Exponents F V)

def θ (φ : V) : Class F → ℝ := theta (X.toFun φ)

def graphFibreValuesOfTheta (φ : V) : Data F :=
  ⟨X.θ φ, fun v => fibreIntegral v (X.toFun φ), fun v => fibreIntegral v (X.toFun (X.mirror φ))⟩

def point (p : Point F) : Val V := toVal fun φ => (X.graphFibreValuesOfTheta φ).extend p

def surface : Set (Val V) := range X.point

def restrict (D : Val V → ℝ) : Point F → ℝ := fun p => D (X.point p)

def pull (a : 𝔸[F]ˣ) (D : Val V → ℝ) : Val V → ℝ :=
  fun G => D (G.comp (X.act a))

structure IsIntersectionForm (T : (Val V → ℝ) → (Val V → ℝ) → ℝ) : Prop where
  symm : ∀ D D', IsToric D → IsToric D' → T D D' = T D' D
  add : ∀ D₁ D₂ D', IsToric D₁ → IsToric D₂ → IsToric D' → T (D₁ + D₂) D' = T D₁ D' + T D₂ D'
  unit : ∀ φ D, IsToric D → T (lin φ) D = 0
  disjoint : ∀ D D', IsToric D → IsToric D' → (∀ G ∈ X.surface, D G * D' G = 0) → T D D' = 0
  nonneg : ∀ D P, IsToric D → IsPolytope P → (∀ G ∈ X.surface, 0 ≤ D G) → 0 ≤ T D P

def IsEquivariant (T : (Val V → ℝ) → (Val V → ℝ) → ℝ) : Prop :=
  ∀ a D D', IsToric D → IsToric D' → T (X.pull a D) (X.pull a D') = (inorm a)⁻¹ * T D D'

structure Square where
  T : (Val V → ℝ) → (Val V → ℝ) → ℝ
  isIntersectionForm : X.IsIntersectionForm T
  isEquivariant : X.IsEquivariant T
  ne_zero : ∃ D D', IsToric D ∧ IsToric D' ∧ T D D' ≠ 0

def IsPositive (Y : Numbers V 2) : Prop :=
  ∀ D P, IsToric D → IsPolytope P → (∀ G ∈ X.surface, 0 ≤ D G) →
    0 ≤ Y.num (Grand.Chow.of D * Grand.Chow.of P)

structure NumbersSquare where
  Y : Numbers V 2
  isPositive : X.IsPositive Y
  isEquivariant : X.IsEquivariant fun D D' => Y.num (Grand.Chow.of D * Grand.Chow.of D')
  exists_pos : ∃ Q, IsPolytope Q ∧ 0 < Y.num (Grand.Chow.of Q * Grand.Chow.of Q)

def IsRuling (v : Place F) (Z : Val V → ℝ) : Prop := IsToric Z ∧ X.restrict Z = Point.z v

def IsToricExtensionOfDualFibreCoeff (v : Place F) (Z' : Val V → ℝ) : Prop := IsToric Z' ∧ X.restrict Z' = Point.dualFibreCoeff v

def HasRulings : Prop := ∀ v, (∃ Z, X.IsRuling v Z) ∧ ∃ Z', X.IsToricExtensionOfDualFibreCoeff v Z'

def IsNormalisedForm (T : (Val V → ℝ) → (Val V → ℝ) → ℝ) : Prop :=
  X.HasRulings ∧ ∀ v w Z Z', X.IsRuling v Z → X.IsToricExtensionOfDualFibreCoeff w Z' → T Z Z' = 1

variable {X}

def Square.IsNormalised (S : X.Square) : Prop := X.IsNormalisedForm S.T

def NumbersSquare.T (S : X.NumbersSquare) (D D' : Val V → ℝ) : ℝ :=
  S.Y.num (Grand.Chow.of D * Grand.Chow.of D')

def NumbersSquare.IsNormalised (S : X.NumbersSquare) : Prop := X.IsNormalisedForm S.T

variable (X)

section Model

variable (α : Type*) [Lattice α] [OrderBot α] [RankLattice α]

structure Model where
  M : Monomials V α 2
  S : X.Square
  normalised : S.IsNormalised
  rk_Γ : ∀ P, IsPolytope P → RankLattice.rk (M.Γ P) = S.T P P / 2

variable {X α}

end Model

end Exponents

variable (F)

abbrev ExponentSpace : Type := Grand.Exponent (1 * Module.finrank ℚ F)

def exponents : Exponents F (ExponentSpace F) :=
  letI : Grand.HasField (1 * Module.finrank ℚ F) := Grand.HasField.of F 1 one_pos
  { toFun := fun φ x => φ (Grand.adelicCoordinates (1 * Module.finrank ℚ F) fun _ => x)
    mirror := (Grand.Exponent.exponentFieldMirror (n := 1 * Module.finrank ℚ F)).toAddMonoidHom
    act := fun a => DistribSMul.toAddMonoidHom (ExponentSpace F)
      (Grand.ideleGL (1 * Module.finrank ℚ F) a)⁻¹ }

abbrev surface : Set (Val (ExponentSpace F)) := (exponents F).surface

abbrev Square : Type := (exponents F).Square

abbrev NumbersSquare : Type := (exponents F).NumbersSquare

end MainClauses.RuledForms
