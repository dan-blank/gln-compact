import AnabelianGeometry.Foundations.Statements.UnitRootCharacters.Reciprocity
import AnabelianGeometry.Foundations.Statements.UnitRootCharacters.Part06

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {k L κ F : Type} [Field k] [Field L] [Algebra k L] [Field κ] [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F]
def IsConstantReduction (w : ValuationSubring κ) (u : ValuationSubring F) (rd : u →+* L) (rp : B.HPlace κ F → B.HPlace k L) : Prop := u.comap (algebraMap κ F) = w ∧ IsLocalHom rd ∧
  (∀ f : L, ∃ h : algebraMap L F f ∈ u, rd ⟨_, h⟩ = f) ∧ (∀ f : F, ∃ a : κ, u.valuation f = u.valuation (algebraMap κ F a)) ∧ (∀ x f, f ∈ (rp x).1 → algebraMap L F f ∈ x.1 ∧ vl x (algebraMap L F f) ∈ w) ∧
  (∀ f : u, rd f ≠ 0 → dvF k (rd f) = Finsupp.mapDomain rp (dvF κ (f : F))) ∧
  ∀ (f : u) y, (∀ x, rp x = y → (f : F) ∈ x.1) → rd f ∈ y.1 ∧ ∀ x, rp x = y → w.valuation (vl x (f : F) - algebraMap k κ (vl y (rd f))) < 1
end
def ForAllConstantFieldExtensions (P : ∀ (k L κ F : Type) [Field k] [Field L] [Algebra k L] [Field κ] [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F], Prop) : Prop := ∀ (k L κ F : Type) [Field k] [IsAlgClosed k] [Field L]
  [Algebra k L] [Field κ] [IsAlgClosed κ] [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F], B.IsFunField k L → B.IsFunField κ F → Algebra.trdeg k κ = 1 →
  (∀ a, algebraMap L F (algebraMap k L a) = algebraMap κ F (algebraMap k κ a)) → Subfield.closure (Set.range (algebraMap L F) ∪ Set.range (algebraMap κ F)) = ⊤ →
  (∃ f : L, algebraMap L F f ∉ Set.range (algebraMap κ F)) → P k L κ F
def ConstantReductionExists₂ : Prop := ForAllConstantFieldExtensions fun k L κ F _ _ _ _ _ _ _ _ => (∀ w : ValuationSubring κ, w ≠ ⊤ → (∀ a, algebraMap k κ a ∈ w) → ∃ u rd rp, IsConstantReduction (k := k) (L := L) (F := F) w u rd rp) ∧
  ∀ f : F, f ≠ 0 → ∃ S : Finset κ, 0 ∉ S ∧ ∀ w u rd rp, IsConstantReduction (k := k) (L := L) w u rd rp → (∀ a ∈ S, w.valuation a = 1) → u.valuation f = 1
def GenericConstantReduction : Prop := ForAllConstantFieldExtensions fun k L κ F _ _ _ _ _ _ _ _ => ∀ E : B.HDiv κ F, ∃ S : Finset κ, 0 ∉ S ∧ ∀ w u rd rp, IsConstantReduction (k := k) (L := L) w u rd rp → (∀ a ∈ S, w.valuation a = 1) →
  Module.finrank k (B.LSp (Finsupp.mapDomain rp E : B.HDiv k L)) = Module.finrank κ (B.LSp E)
def ReductionLevelClassProperty : Prop := ForAllConstantFieldExtensions fun k L κ F _ _ _ _ _ _ _ _ => ∀ (w : ValuationSubring κ) (u : ValuationSubring F) (rd : u →+* L) (rp : B.HPlace κ F → B.HPlace k L) (ϖ : κ) (f : B.HPlace k L → u) (G : F), IsConstantReduction (k := k) (L := L) w u rd rp → w.valuation ϖ < 1 → (Function.support f).Finite → G ≠ 0 →
  (∀ x, dvF κ G x = dvF κ (1 + algebraMap κ F ϖ * f (rp x)) x) → ∃ (a : κ) (h : u), algebraMap κ F a * G = 1 + algebraMap κ F ϖ * h ∧ (ϖ ≠ 0 → ∀ y, rd (f y) - rd h ∈ y.1)
end FunctionFieldLFunctionRoots₂
end G
end PadicSections
