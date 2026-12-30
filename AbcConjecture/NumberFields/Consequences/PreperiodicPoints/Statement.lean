module
public import AbcConjecture.NumberFields.Vojta.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.Preperiodic
open NumberField Height IsDedekindDomain Real Module MvPolynomial
variable {F : Type} [Field F]

def bracket (x y : Fin 2 → F) : F := x 0 * y 1 - x 1 * y 0
structure RatMap (F : Type) [Field F] (δ : ℕ) where
  form : Fin 2 → MvPolynomial (Fin 2) F
  homogeneous : ∀ e, (form e).IsHomogeneous δ
  coprime : ∀ x : Fin 2 → AlgebraicClosure F, (∀ e, aeval x (form e) = 0) → x = 0
namespace RatMap
variable {δ : ℕ} (f : RatMap F δ)
def lift (x : Fin 2 → F) : Fin 2 → F := fun e => eval x (f.form e)
def IsPreperiodic (x : Fin 2 → F) : Prop := x ≠ 0 ∧ ∃ i j : ℕ, i < j ∧ bracket (f.lift^[i] x) (f.lift^[j] x) = 0
def CountLe (B : ℕ) : Prop := {P : Projectivization F (Fin 2 → F) | f.IsPreperiodic P.rep}.encard ≤ B
variable [NumberField F]
def size : ℝ := logHeight (fun p : Fin 2 × Fin (δ + 1) =>
  (f.form p.1).coeff (Finsupp.single (0 : Fin 2) (p.2 : ℕ) + Finsupp.single (1 : Fin 2) (δ - (p.2 : ℕ)))) + finrank ℚ F
def Conj (g : RatMap F δ) (M : GL (Fin 2) F) : Prop := ∀ x, g.lift (M.val.mulVec x) = M.val.mulVec (f.lift x)
def Framed : Prop := f.IsPreperiodic ![0, 1] ∧ f.IsPreperiodic ![1, 1] ∧ f.IsPreperiodic ![1, 0]
def Minimal : Prop := f.Framed ∧ ∀ g M, f.Conj g M → g.Framed → f.size ≤ g.size
def Normal : Prop := f.Minimal ∧ IntermediateField.adjoin ℚ {t : F | f.IsPreperiodic ![t, 1]} = ⊤
end RatMap

def UniformBound : Prop := ∀ δ, 2 ≤ δ → ∀ d, ∃ B, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ f : RatMap F δ, f.CountLe B
variable [NumberField F] {k : ℕ}
def Reduction : Prop := (∀ δ, 2 ≤ δ → ∀ d, ∃ B, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ f : RatMap F δ, f.Normal → f.CountLe B) → UniformBound
def Discriminant : Prop := ∀ d, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (S : Set F) (J : ℝ), 1 ≤ J → (∀ t ∈ S, logHeight₁ t ≤ J) → IntermediateField.adjoin ℚ S = ⊤ → log |(discr F : ℝ)| ≤ C * J
end AbcNumberFields.Preperiodic
