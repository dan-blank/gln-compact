import AnabelianGeometry.Foundations.ModuliSpaces.LabelledCurves.Defs
import AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera
import AnabelianGeometry.Foundations.LFunctions.OrbitEulerProducts.Statement
import AnabelianGeometry.Foundations.Families.CurveModels.PoleFunctions
import AnabelianGeometry.Foundations.Families.DefinableFunctions.ClosureProperties
import AnabelianGeometry.Foundations.Curves.GoodReduction.Statements

namespace PadicSections
namespace G
namespace LabelledCurveModuli
open B HR
noncomputable section
structure BadPlacesBaseData (p : ℕ) (K : Type) [Field K] where
  S₀ : Set (ValuationSubring K)
  up : ValuationSubring K → ValuationSubring (HE.Cl K)
  dg : ValuationSubring K → ℕ
  ze : ℕ → kF (K := K) p
variable {p : ℕ} {K : Type} [Field K] (Β : BadPlacesBaseData p K)
def BadPlacesBaseData.IsValidBase (l : ℕ) : Prop := Β.S₀.Finite ∧ ⊤ ∈ Β.S₀ ∧ (∀ v, HE.below (Β.up v) = v) ∧
  (∀ v ∉ Β.S₀, HE.DegIs p (Β.up v) (Β.dg v)) ∧ (∀ b, Β.ze (b + 1) ^ l = Β.ze b) ∧ ∀ b, IsPrimitiveRoot (Β.ze b) (l ^ b)
abbrev RootsOfUnityFixingSubgroup₂ (K : Type) [Field K] (l b : ℕ) : Subgroup (HE.GK K) := (HE.adjRoots (K := K) l b).fixingSubgroup
def BadPlacesBaseData.IsFrobeniusAtConjugate (v : ValuationSubring K) (s : kF (K := K) p ≃+* kF (K := K) p) (a : ℕ) (g : HE.GK K) : Prop :=
  v ∉ Β.S₀ ∧ ∃ σ : HE.GK K, (∀ x, (s x : HE.Cl K) = σ x) ∧ HE.Fr p g (HE.act σ (Β.up v)) (Β.dg v * a)
def BadPlacesBaseData.IsLocallyConstantInFrobenius (l b : ℕ) (N : ValuationSubring K → (kF (K := K) p ≃+* kF (K := K) p) → ℕ → ℤ) : Prop :=
  ∀ c : ℕ, ∃ (ν : RootsOfUnityFixingSubgroup₂ K l b → ZMod (p ^ c)) (S : Set (ValuationSubring K)), IsLocallyConstant ν ∧ S.Finite ∧
    ∀ v ∉ S, ∀ s a (g : RootsOfUnityFixingSubgroup₂ K l b), Β.IsFrobeniusAtConjugate v s a g → ν g = N v s a
def BadPlacesBaseData.IsArtinDeterminantQuotient (l b : ℕ) (Z : ValuationSubring K → (kF (K := K) p ≃+* kF (K := K) p) → ℕ → PowerSeries (kF (K := K) p) → Prop) : Prop :=
  ∃ (m₁ m₂ : ℕ) (U₁ : RootsOfUnityFixingSubgroup₂ K l b →* GL (Fin m₁) (kF (K := K) p)) (U₂ : RootsOfUnityFixingSubgroup₂ K l b →* GL (Fin m₂) (kF (K := K) p))
    (S : Set (ValuationSubring K)), IsOpen (U₁.ker : Set (RootsOfUnityFixingSubgroup₂ K l b)) ∧ IsOpen (U₂.ker : Set (RootsOfUnityFixingSubgroup₂ K l b)) ∧ S.Finite ∧
    ∀ v ∉ S, ∀ s a (g : RootsOfUnityFixingSubgroup₂ K l b), Β.IsFrobeniusAtConjugate v s a g → ∀ z, Z v s a z →
      z * (↑(U₁ g).val.charpolyRev : PowerSeries (kF (K := K) p)) = (↑(U₂ g).val.charpolyRev : PowerSeries (kF (K := K) p))
variable {n : ℕ} (X : ValuationSubring K → Cu (kF (K := K) p) n) (ph : ∀ v, (X v).A ≃+* (X v).A)
def Loc (g : ℕ) : Prop := ∀ v ∉ Β.S₀, IsHyperbolicCurveData _ (X v).L (X v).A g (X v).S ∧ (X v).IsFrobeniusOfExponent₂ (p ^ Β.dg v) (ph v)
def A0 (l : ℕ) : Prop := ∀ τ : TestDatum l n, τ.b = 0 → τ.r = 0 → ∃ (m : ℕ) (ρ : HE.GK K →* GL (Fin m) ℂ),
  IsOpen (ρ.ker : Set (HE.GK K)) ∧ ∀ v s a g, Β.IsFrobeniusAtConjugate v s a g → (ρ g).val.trace = cnt (X v) τ 1 (ph v ^ a)
def Mod (l : ℕ) : Prop := ∀ τ : TestDatum l n,
  Β.IsLocallyConstantInFrobenius l τ.b (fun v s a => cnt (X v) τ (s.symm (Β.ze τ.b)) (ph v ^ a)) ∧
  Β.IsArtinDeterminantQuotient l τ.b fun v s a => IsHurwitzOrbitEulerProduct (X v) τ (s.symm (Β.ze τ.b)) (Β.ze τ.b) (ph v ^ a)
def Red (l g : ℕ) (ex : Prop) (Y : Cu (HE.Cl K) n) (mA : HE.GK K → Y.L ≃+* Y.L) : Prop :=
  ∀ v ∉ Β.S₀, ∃ (W : ValuationSubring (twT _ Y.L Y.A l (Set.range Y.S))) (X' : Cu (kF (K := K) p) n) (r : _) (be : _)
    (θ : X'.L ≃+* (X v).L) (s : kF (K := K) p ≃+* kF (K := K) p), (ex → s = RingEquiv.refl _) ∧
    (∀ c, algebraMap Y.L _ (algebraMap _ Y.L c) ∈ W ↔ c ∈ Β.up v) ∧ TowerReductionStatements.IsGoodTowerReduction (A' := X'.A) p l g Y.S W X'.S r be ∧
    (∀ c, θ (algebraMap _ _ c) = algebraMap _ _ (s c)) ∧ (∀ i x, x ∈ (X'.S i).1 ↔ θ x ∈ ((X v).S i).1) ∧
    ∀ g₁, HE.Fr p g₁ (Β.up v) (Β.dg v) → ∀ (x : Y.L) (h : algebraMap Y.L _ x ∈ W) (y : X'.L), r ⟨_, h⟩ = algebraMap _ _ y →
      ∃ (h' : algebraMap Y.L _ (mA g₁ x) ∈ W) (y' : X'.L), r ⟨_, h'⟩ = algebraMap _ _ y' ∧
        ph v (algebraMap _ _ (θ y)) = algebraMap _ _ (θ y')
end
end LabelledCurveModuli
end G
end PadicSections
