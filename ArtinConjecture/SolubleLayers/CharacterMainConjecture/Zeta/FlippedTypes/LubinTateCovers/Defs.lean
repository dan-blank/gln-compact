import ArtinConjecture.SolubleLayers.PadicPeriods.TestVector
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.Defs
import ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.FractionsDefs
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison
open Rec Filter Topology Function
set_option linter.unusedSectionVars false
variable {p f : ℕ} [Fact p.Prime] {K₀ κ : Type} [NormedField K₀] [NormedAlgebra ℚ_[p] K₀] [FiniteDimensional ℚ_[p] K₀]
  [Field κ] [Fintype κ] [CharP κ p] {B : P.Boundary p ℂ_[p]} {d : Type} [Fintype d] [DecidableEq d]

variable (p f K₀) in
structure Unr where
  e : ℕ → Emb p K₀
  r : Emb p K₀ → ℕ
  e_r : ∀ τ, e (r τ) = τ
  r_e : ∀ n, r (e n) = n % f
  t : K₀
  root : IsPrimitiveRoot t (p ^ f - 1)
  e_t : ∀ n, e n t = e 0 t ^ p ^ n
  basis : ∃ b : Module.Basis (Fin f) ℚ_[p] K₀, ∀ i, b i = t ^ i.1

def toEx (a : Rec.Pole p d) (i : d) : P.Phase.IntAwayPrime p := ⟨a.e i, let ⟨n, m, h⟩ := (a.e i).2; ⟨n, m, mod_cast h⟩⟩

variable (C : Rec.Cover p K₀ Unit)

variable {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [Algebra K₀ K] [IsScalarTower ℚ_[p] K₀ K]

variable (K₀) in
def res (τ : Emb p K) : Emb p K₀ := τ.comp (IsScalarTower.toAlgHom ℚ_[p] K₀ K)

structure Induced (b : Module.Basis d K₀ K) where
  G : Rec.Cover p K d
  x : G.X ≃+ (d → C.X)
  T_eq : ∀ y i, G.D.T y i = C.D.T (x y i) ()
  q_eq : ∀ τ y, G.q τ y = ∑ i, τ (b i) * C.q (res K₀ τ) (x y i)
  smul : ∀ (a : K) y i, x (a • y) i = ∑ j, b.repr (a * b j) i • x y j

variable {C} in
def Induced.pt {b : Module.Basis d K₀ K} (H : Induced C b) (ξ : C.X) : H.G.X := H.x.symm fun i => b.repr 1 i • ξ

end ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison
