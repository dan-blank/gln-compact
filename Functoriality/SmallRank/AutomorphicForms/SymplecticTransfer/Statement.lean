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
def EmbedsInFunctionSpace (P : Set (H → X)) (ρ : Rp H) : Prop := ∃ T : ρ.Y →ₗ[ℂ] (H → X), Function.Injective T ∧
  (∀ y, T y ∈ P) ∧ ∀ g y, T (ρ.π g y) = rt g (T y)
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
def IsLeviTensorProduct (Y : Rp (leviSp v D.lam)) : Prop := ∃ E : Y.Y ≃ₗ[ℂ] D.Y,
  ∀ (l : leviSp v D.lam) a h, D.Comp l.1 a h → ∀ y, E (Y.π l y) = D.act a h (E y)
def Ind (r : ℤ → ℝ) : Set (Sp n (Fv F v) → D.Y) := {f | FSmooth f ∧ ∀ p ∈ parabolicSp v D.lam, ∀ a h g,
  D.Comp p a h → f (p * g) =
    ((∏ c ∈ positiveWeightValues D.lam, ‖(a c).val.det‖ ^ (r c + rhoL D.lam c) : ℝ) : ℂ) • D.act a h (f g)}
end SymplecticLeviDatum
abbrev sqL {lam : Fin n → ℤ} (τ : LeviSquareIntegrable v lam) : Rp (leviSp v lam) := ⟨τ.V, τ.π⟩
def IsSymplecticDiscreteSeries (σ : Rp (Sp n (Fv F v))) : Prop := ∃ (τ : LeviSquareIntegrable v (0 : Fin n → ℤ)) (e : σ.Y ≃ₗ[ℂ] τ.V),
  ∀ (g : leviSp v (0 : Fin n → ℤ)) y, e (σ.π g.1 y) = τ.π g (e y)
def SymplecticLeviDatum.SqG (D : SymplecticLeviDatum v n) : Prop := ∀ c ∈ positiveWeightValues D.lam, ∃ d : SqInt v (Blk D.lam c), IsIsomorphicRep (D.δ c) (AutomorphicComparison.squareIntegrableRep d)
end loc
section par
variable (x : WeilDeligneTheory.Pt)
def liftParameterList {n : ℕ} (D : SymplecticLeviDatum x.v n) (r : ℤ → ℝ) (φ₀ : WeilDeligneTheory.Par x) : List (WeilDeligneTheory.Par x) :=
  let l := ((positiveWeightValues D.lam).sort (· ≥ ·)).map fun c => shift (r c) (rec' x _ (D.δ c))
  l ++ φ₀ :: (l.map dualP).reverse
def GenCon (ψ : AddChar x.K Circle) (N : ℕ) (l : List (WeilDeligneTheory.Par x)) (φ : WeilDeligneTheory.Par x) : Prop :=
  ∃ (β : Blocks N) (π : ∀ i, Rp (GLv (β.B i) x.v)) (ρ : Rp (GLv (Fin N) x.v)), (∀ i, (π i).Good) ∧
    (List.ofFn fun i => rec' x _ (π i)) = l ∧ ρ.Good ∧ AutomorphicComparison.IsSubquotientRep (AutomorphicComparison.ParabolicInducedSpace β π 0) ρ ∧ AutomorphicRepresentationsGL.Generic ρ ψ ∧
    rec' x _ ρ = φ
def IsSubrepOfSegmentInduction {n : ℕ} (ψ : AddChar x.K Circle) (ρ : Rp (Sp n x.K)) (D : SymplecticLeviDatum x.v n) (τ : LeviSquareIntegrable x.v D.lam) (r : ℤ → ℝ)
    (𝒲₀ : Submodule ℂ (Sp D.n0 x.K → ℂ)) : Prop := D.IsLeviTensorProduct (sqL τ) ∧ D.SqG ∧ SymplecticBlockSupercuspidal τ ∧ HasWhittakerModel ψ D.σ 𝒲₀ ∧
  EmbedsInFunctionSpace (NormalizedParabolicInduction x.v τ r) ρ ∧ ∃ (k : ℤ) (s : ℤ → WeilDeligneTheory.BoundedIrreducibleWeilCharacter x.k x.P), Set.InjOn s {c | c ∈ positiveWeightValues D.lam ∧ c ≤ k} ∧
    ∀ c ∈ positiveWeightValues D.lam, dualP (l := WeilDeligneTheory.locOf x) {((s c, 0), 0)} = {((s c, 0), 0)} ∧ ∃ a b : ℕ,
      if k < c then 0 < b ∧ b < a ∧ a % 2 = b % 2 ∧
        shift (r c) (rec' x _ (D.δ c)) = {((s c, (a + b) / 2 - 1), ((a : ℝ) - b) / 4)}
      else 2 ≤ a ∧ shift (r c) (rec' x _ (D.δ c)) = {((s c, a / 2 - 1), ((a + a % 2 : ℕ) : ℝ) / 4)}
end par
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
