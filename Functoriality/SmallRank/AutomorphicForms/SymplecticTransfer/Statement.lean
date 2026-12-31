import Functoriality.SmallRank.AutomorphicForms.Definitions.SmoothRepresentationTheorems
section
open NumberField Matrix MeasureTheory
open scoped Classical TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.Sp
open AdelicSymplecticBasics SymplecticTransfer
open AutomorphicComparison (Rp GLv)
open SymmetricPowerDeduction.Loc
section gen
variable {H X : Type} [Group H] [AddCommGroup X] [Module ℂ X]
def IsIsoToFunctionSpace (P : Set (H → X)) (ρ : Rp H) : Prop := ∃ T : ρ.Y →ₗ[ℂ] (H → X), Function.Injective T ∧
  Set.range T = P ∧ ∀ g y, T (ρ.π g y) = rt g (T y)
end gen
section loc
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
def HasWhittakerModel (ψ : AddChar (Fv F v) Circle) (ρ : Rp (Sp n (Fv F v))) (𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)) : Prop :=
  IsWhittakerModel₂ ψ 𝒲 ∧ IsIsoToFunctionSpace (X := ℂ) 𝒲 ρ
def positiveWeightValues (lam : Fin n → ℤ) : Finset ℤ := (Finset.univ.image lam).filter (0 < ·)
def rhoL (lam : Fin n → ℤ) (c : ℤ) : ℝ := ((Finset.univ.filter fun a => lam a < c).card : ℝ) +
  (((Finset.univ.filter fun a => lam a = c).card : ℝ) + 1) / 2
structure SymplecticLeviDatum (v : Pl F) (n : ℕ) where
  lam : Fin n → ℤ
  anti : Antitone lam
  pos : ∀ a, 0 ≤ lam a
  n0 : ℕ
  e : Fin n0 ↪o Fin n
  he : ∀ a, lam a = 0 ↔ a ∈ Set.range e
  δ : ∀ c, Rp (GLv (Blk lam c) v)
  σ : Rp (Sp n0 (Fv F v))
  gδ : ∀ c ∈ positiveWeightValues lam, (δ c).Good
  gσ : σ.Good
namespace SymplecticLeviDatum
variable (D : SymplecticLeviDatum v n)
abbrev Y : Type := (⨂[ℂ] c : positiveWeightValues D.lam, (D.δ c).Y) ⊗[ℂ] D.σ.Y
def act (a : ∀ c, GLv (Blk D.lam c) v) (h : Sp D.n0 (Fv F v)) : Module.End ℂ D.Y :=
  TensorProduct.map (PiTensorProduct.map fun c : positiveWeightValues D.lam => (D.δ c).π (a c)) (D.σ.π h)
def Comp (p : Sp n (Fv F v)) (a : ∀ c, GLv (Blk D.lam c) v) (h : Sp D.n0 (Fv F v)) : Prop :=
  (∀ c ∈ positiveWeightValues D.lam, ∀ i j : Blk D.lam c, p.val (.inl i.1) (.inl j.1) = (a c).val i j) ∧
  ∀ x y, p.val (Sum.map D.e D.e x) (Sum.map D.e D.e y) = h.val x y
def Ind (r : ℤ → ℝ) : Set (Sp n (Fv F v) → D.Y) := {f | FSmooth f ∧ ∀ p ∈ parabolicSp v D.lam, ∀ a h g,
  D.Comp p a h → f (p * g) =
    ((∏ c ∈ positiveWeightValues D.lam, ‖(a c).val.det‖ ^ (r c + rhoL D.lam c) : ℝ) : ℂ) • D.act a h (f g)}
end SymplecticLeviDatum
end loc
open SymmetricPowerDeduction
end AutomorphicRepresentationsGL.Sp
end
end
section
open NumberField
noncomputable section
namespace AutomorphicRepresentationsGL.Sp
open AdelicSymplecticBasics SymplecticTransfer
open AutomorphicComparison (Rp)
section gen
variable {H X : Type} [Group H] [AddCommGroup X] [Module ℂ X]
def IsIrreducibleFunctionSpace (P : Set (H → X)) : Prop := ∀ A : Submodule ℂ (H → X), (A : Set _) ⊆ P → IsRightInvariantSpace A → A = ⊥ ∨ (A : Set _) = P
end gen
end AutomorphicRepresentationsGL.Sp
end
end
