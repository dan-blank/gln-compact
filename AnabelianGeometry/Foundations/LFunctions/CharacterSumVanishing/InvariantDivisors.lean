import Mathlib
import AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.InterpolationMap
import AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.InterpolationProperties

noncomputable section

namespace PadicSections
namespace G
namespace TwistRelation

open B V Function FiniteOrbitPeriodicity ResidueTwist

variable {kb F : Type} [Field kb] [IsAlgClosed kb] [Field F] [Algebra kb F] (X : FrobeniusTwistData₂ kb F)

attribute [local instance] Classical.propDecidable

def InvariantEffectiveDivisors (N : ℤ) : Set (HDiv kb F) :=
  {Δ | 0 ≤ Δ ∧ HDiv.push X.s Δ = Δ ∧ (∀ V ∈ X.T, Δ V = 0) ∧ HDiv.deg Δ = N}

def Rel (Δ Δ' : HDiv kb F) : Prop :=
  ∃ f : F, f ≠ 0 ∧ X.s.σ f = f ∧ IsDivOf kb F f (Δ' - Δ)

theorem rel_refl (Δ : HDiv kb F) : Rel X Δ Δ :=
  ⟨1, one_ne_zero, map_one _, fun V t _ => by simp⟩

theorem rel_symm {Δ Δ' : HDiv kb F} (h : Rel X Δ Δ') : Rel X Δ' Δ := by
  obtain ⟨f, hf0, hfs, hfD⟩ := h
  refine ⟨f⁻¹, inv_ne_zero hf0, by rw [map_inv₀, hfs], ?_⟩
  have := isDivOf_inv_neg₂ hfD
  rwa [neg_sub] at this

theorem rel_trans {Δ Δ' Δ'' : HDiv kb F} (h : Rel X Δ Δ') (h' : Rel X Δ' Δ'') : Rel X Δ Δ'' := by
  obtain ⟨f, hf0, hfs, hfD⟩ := h
  obtain ⟨f', hf0', hfs', hfD'⟩ := h'
  refine ⟨f * f', mul_ne_zero hf0 hf0', by rw [map_mul, hfs, hfs'], ?_⟩
  have := isDivOf_mul_add₄ hfD hfD'
  rwa [show Δ' - Δ + (Δ'' - Δ') = Δ'' - Δ by abel] at this

def setoidE (N : ℤ) : Setoid (InvariantEffectiveDivisors X N) where
  r a b := Rel X a.1 b.1
  iseqv := ⟨fun a => rel_refl X a.1, fun h => rel_symm X h, fun h h' => rel_trans X h h'⟩

def invariantDivisorRep (N : ℤ) (Δ : HDiv kb F) : HDiv kb F :=
  if h : Δ ∈ InvariantEffectiveDivisors X N then (@Quotient.out _ (setoidE X N) (@Quotient.mk _ (setoidE X N) ⟨Δ, h⟩)).1
  else Δ

theorem invariantDivisorRep_rel {N : ℤ} {Δ : HDiv kb F} (h : Δ ∈ InvariantEffectiveDivisors X N) : Rel X (invariantDivisorRep X N Δ) Δ := by
  unfold invariantDivisorRep; rw [dif_pos h]
  exact @Quotient.mk_out _ (setoidE X N) ⟨Δ, h⟩

def divOf (f : F) : HDiv kb F :=
  if h : ∃ D : HDiv kb F, IsDivOf kb F f D then Classical.choose h else 0

end TwistRelation
end G
end PadicSections
