module
public import AbcConjecture.NumberFields.Vojta.Effective.Bound
public import AbcConjecture.NumberFields.Vojta.RationalFunctions.TowerRelations
public import AbcConjecture.NumberFields.HeightInequalities.Effective.Size.CompanionMatrices
public import AbcConjecture.NumberFields.HeightInequalities.Effective.VojtaInequality.Hypersurface

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.EffectiveHeightInequalities.Gate
open MvPolynomial AbcNumberFields.V.Rational AbcNumberFields.V.Rational.StagesRelations
open Size.AddMulMatrices (bounded_add bounded_mul bounded_mono)
open FrameVojtaInequalities.HypersurfaceWith (bounded_rename bounded_neg)

namespace StagesWithOfParts

abbrev DegreeMonomials (σ : Type) (κ : ℕ) : Type := {b : σ →₀ ℕ // b.degree = κ}

instance {σ : Type} [Finite σ] (κ : ℕ) : Finite (DegreeMonomials σ κ) := (Finsupp.finite_of_degree_eq κ).to_subtype

noncomputable instance {σ : Type} [Finite σ] (κ : ℕ) : Fintype (DegreeMonomials σ κ) := Fintype.ofFinite _

theorem card_degreeMonomials_le (σ : Type) [Fintype σ] (κ : ℕ) :
    Fintype.card (DegreeMonomials σ κ) ≤ (κ + 1) ^ Fintype.card σ := by
  classical
  have h := Fintype.card_le_of_injective
    (fun b : DegreeMonomials σ κ => fun s : σ =>
      (⟨b.1 s, Nat.lt_succ_of_le ((Finsupp.le_degree s b.1).trans_eq b.2)⟩ : Fin (κ + 1)))
    (fun b b' h => Subtype.ext (Finsupp.ext fun s => congrArg Fin.val (congrFun h s)))
  simpa [Fintype.card_fun, Fintype.card_fin] using h

theorem bounded_monomial {τ : Type} (s : τ →₀ ℕ) : Bounded s.degree (monomial s (1 : ℤ)) := by
  classical
  refine ⟨(totalDegree_monomial s one_ne_zero).trans_le (le_of_eq rfl), ?_⟩
  simpa [support_monomial] using Nat.one_le_two_pow

theorem bounded_X {τ : Type} (i : τ) : Bounded 1 (X i : MvPolynomial τ ℤ) := by
  have h := bounded_monomial (Finsupp.single i 1)
  rw [Finsupp.degree_single] at h
  exact h

theorem bounded_sub {τ : Type} {g : ℕ} {P Q : MvPolynomial τ ℤ} (hP : Bounded g P) (hQ : Bounded g Q) :
    Bounded (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact bounded_add hP (bounded_neg hQ)

end StagesWithOfParts

end AbcNumberFields.V.EffectiveHeightInequalities.Gate
