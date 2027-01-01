module
public import AbcConjecture.NumberFields.Vojta.Statement
public import AbcConjecture.NumberFields.Foundations.LiouvilleRule

@[expose] public section

noncomputable section
namespace AbcNumberFields.V
open NumberField Height Module AbcVojtaHyperbolicity

structure Point (K F : Type) [Field K] [Field F] where
  A : Subring K
  φ : A →+* F

open Classical in
def Point.val {K F : Type} [Field K] [Field F] (z : Point K F) (y : K) : F := if h : y ∈ z.A then z.φ ⟨y, h⟩ else 0

open Classical in
def frameSum {F B ι : Type} [Field F] [NumberField F] (j : B → F) (u : B → ι → F) (a : InfinitePlace F → B)
    (b : FinitePlace F → B) : ℝ :=
  ∑ v : InfinitePlace F, v.mult * Real.log (v (j (a v))) +
    ∑ᶠ w : FinitePlace F, (Real.log (w (j (b w))) -
      if ∃ i, w (u (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)

structure Fibration : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  κ : IntermediateField ℚ K
  fg_base : κ.FG
  fg : (⊤ : IntermediateField κ K).FG
  s : ℕ
  T : Fin s → K
  basis : IsTranscendenceBasis κ T
  D : Fin s → Derivation ℚ K K
  vertical : ∀ i, ∀ x ∈ κ, D i x = 0
  dual : ∀ i j, D i (T j) = if i = j then 1 else 0

attribute [instance] Fibration.field Fibration.charZero

end AbcNumberFields.V
