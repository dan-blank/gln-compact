import Mathlib

namespace AbsoluteGrothendieck.SecondMomentDistributions
open Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

abbrev Dist (X : Type) [TopologicalSpace X] := LocallyConstant X ℂ_[p] →ₗ[ℂ_[p]] ℂ_[p]
abbrev Lat (ι : Type) := ι → ℤ_[p]

def IsInd {X : Type} [TopologicalSpace X] (f : LocallyConstant X ℂ_[p]) (S : Set X) : Prop :=
  ∀ x, (x ∈ S → f x = 1) ∧ (x ∉ S → f x = 0)

def U2 : Set ℤ_[p] := {u | ‖u - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ)}

def cell {ι : Type} (n : ℕ) (a : Lat p ι) : Set (Lat p ι) :=
  {x | ∀ i, ‖x i - a i‖ ≤ (p : ℝ) ^ (-(n : ℤ))}

def HasOrderTwoGrowth {ι : Type} (μ : Dist p (Lat p ι)) : Prop :=
  ∃ c : ℕ, ∀ (n : ℕ) (a : Lat p ι) f, IsInd p f (cell p n a) → ‖μ f‖ ≤ (p : ℝ) ^ (2 * n + c)

def FT {ι : Type} (μ : Dist p (Lat p ι)) (B : ℝ) : Prop :=
  ∀ ψ : LocallyConstant (Lat p ι) ℂ_[p], ψ 0 = 1 → (∀ x y, ψ (x + y) = ψ x * ψ y) → ‖μ ψ‖ ≤ B

def Rat {X : Type} [TopologicalSpace X] (μ : Dist p X) : Prop :=
  ∀ f S, IsInd p f S → μ f ∈ Set.range (algebraMap ℚ_[p] ℂ_[p])

def Inv {X : Type} [TopologicalSpace X] (μ : Dist p X) (T : X → X) : Prop :=
  ∀ f g : LocallyConstant X ℂ_[p], (∀ x, g x = f (T x)) → μ g = μ f

def Sc {ι : Type} (μ : Dist p (Lat p ι)) : Prop := ∀ b ∈ U2 p, Inv p μ (fun x => b • x)

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

def IsHom (U : Subgroup F) (lam : F → ℤ_[p]) : Prop :=
  ContinuousOn lam U ∧ ∀ x ∈ U, ∀ y ∈ U, lam (x * y) = lam x + lam y

def NN (n : ℕ) (V : Subgroup F) : Set F :=
  {x | x ∈ V ∧ ∀ lam, IsHom p V lam → ‖lam x‖ ≤ (p : ℝ) ^ (-(n : ℤ))}

def LevelKernelClosure (n : ℕ) (V : Subgroup F) : Subgroup F := Subgroup.closure (NN p n V)

def Keeps (T : F → F) (V : Subgroup F) : Prop := ∀ x, T x ∈ V ↔ x ∈ V

def ProP (F : Type) [Group F] [TopologicalSpace F] : Prop :=
  ∀ N : Subgroup F, IsOpen (N : Set F) → N.Normal → ∃ n : ℕ, N.index = p ^ n

def HasAbelianisationCoordinates (V : Subgroup F) : Prop :=
  (∃ (h : ℕ) (π : Fin h → F → ℤ_[p]), (∀ i, IsHom p V (π i)) ∧
    (∀ a : Fin h → ℤ_[p], ∃ x ∈ V, ∀ i, π i x = a i) ∧
    ∀ lam, IsHom p V lam → ∃ c : Fin h → ℤ_[p], ∀ x ∈ V, lam x = ∑ i, c i * π i x) ∧
  ∀ (n : ℕ) (t : V →* Multiplicative (ZMod (p ^ n))), IsLocallyConstant t →
    ∀ x : V, (x : F) ∈ NN p n V → t x = 1

def Fr (V : Subgroup F) : Prop :=
  ∀ (k : ℕ), ∀ x ∈ V, x ∉ NN p 1 V → ∀ g ∈ V,
    (∀ lam, IsHom p (Subgroup.closure ({x} ∪ NN p k V)) lam → lam (g * x * g⁻¹) = lam x) →
    g ∈ Subgroup.closure ({x} ∪ NN p k V)

def EigenclassElements (φ : MulAut F) : Set F :=
  {d | ∀ V : Subgroup F, IsOpen (V : Set F) → d ∈ V → ∃ (j : ℕ) (u : ℤ_[p]),
    Keeps (φ ^ p ^ j : MulAut F) V ∧ ∀ lam, IsHom p V lam → lam ((φ ^ p ^ j) d) = u * lam d}

def SurfSys (V : Subgroup F) (g : ℕ) (a b : Fin g → V) : Prop :=
  2 ≤ g ∧ (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod = 1 ∧
    ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ α β : Fin g → P,
      (List.ofFn fun i => α i * β i * (α i)⁻¹ * (β i)⁻¹).prod = 1 →
      ∃! t : V →* P, IsLocallyConstant t ∧ (∀ i, t (a i) = α i) ∧ ∀ i, t (b i) = β i

def Surf (V : Subgroup F) : Prop := ∃ (g : ℕ) (a b : Fin g → V), SurfSys p V g a b

def FreeSys (V : Subgroup F) (h : ℕ) (a : Fin h → V) : Prop :=
  ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ α : Fin h → P,
    ∃! t : V →* P, IsLocallyConstant t ∧ ∀ i, t (a i) = α i

def IsFreeProP (V : Subgroup F) : Prop := ∃ (h : ℕ) (a : Fin h → V), FreeSys p V h a
end Group

def SurfaceGroupSecondMoment : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F], (∀ V : Subgroup F, IsOpen (V : Set F) → Surf p V) →
    ∀ V : Subgroup F, IsOpen (V : Set F) → HasAbelianisationCoordinates p V ∧ Fr p V

def FreenessStatement : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F], (∀ V : Subgroup F, IsOpen (V : Set F) → IsFreeProP p V) →
    ∀ V : Subgroup F, IsOpen (V : Set F) → HasAbelianisationCoordinates p V ∧ Fr p V

def PresentationImpHypotheses : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F], (∀ V : Subgroup F, IsOpen (V : Set F) → Surf p V ∨ IsFreeProP p V) →
    ∀ V : Subgroup F, IsOpen (V : Set F) → HasAbelianisationCoordinates p V ∧ Fr p V

end
end AbsoluteGrothendieck.SecondMomentDistributions
