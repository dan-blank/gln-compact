import Mathlib
import AnabelianGeometry.Foundations.AutomorphicForms.WhittakerZetaSums.ExpansionStatement
import AnabelianGeometry.Foundations.AutomorphicForms.WhittakerZetaSums.PointwiseRecurrence

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem localUnitIdeleOfResidue_apply (v : B.HPlace ka K) (r : (PlaceResidueField ka K v)ˣ) (w : B.HPlace ka K) :
    ((localUnitIdeleOfResidue v r : Ide ka K) : B.HPlace ka K → Kˣ) w =
      if w = v then Units.mk0 (resLift v (r : PlaceResidueField ka K v)) (resLift_ne_zero v r) else 1 := by
  simp only [localUnitIdeleOfResidue, Function.update_apply]; rfl

theorem prod_subtype_ite_eq_dite {β : Type} [CommMonoid β] (f : Finset (B.HPlace ka K))
    (x : f → β) (v : B.HPlace ka K) :
    ∏ w : f, (if v = w.1 then x w else 1) = if h : v ∈ f then x ⟨v, h⟩ else 1 := by
  by_cases hv : v ∈ f
  · rw [dif_pos hv]
    have : ∀ w : f, (if v = w.1 then x w else 1) = if w = ⟨v, hv⟩ then x w else 1 := by
      intro w
      by_cases h : w = ⟨v, hv⟩
      · subst h; simp
      · rw [if_neg h, if_neg]; intro h'; exact h (Subtype.ext h'.symm)
    rw [Finset.prod_congr rfl (fun w _ => this w), Finset.prod_ite_eq']
    simp
  · rw [dif_neg hv]
    exact Finset.prod_eq_one fun w _ => by
      rw [if_neg]; intro h; exact hv (h ▸ w.2)

theorem residueLiftIdele_eq_prod (f : Finset (B.HPlace ka K)) (u : ∀ w : f, (PlaceResidueField ka K w.1)ˣ) :
    residueLiftIdele f u = ∏ w : f, localUnitIdeleOfResidue w.1 (u w) := by
  apply Subtype.ext
  funext v
  rw [Subgroup.val_finsetProd, Finset.prod_apply]
  simp only [localUnitIdeleOfResidue_apply]
  rw [prod_subtype_ite_eq_dite f (fun w => Units.mk0 (resLift w.1 ((u w : PlaceResidueField ka K w.1)))
    (resLift_ne_zero w.1 (u w))) v]
  rfl

theorem sum_subtype_ite_eq_dite {β : Type} [AddCommMonoid β] (f : Finset (B.HPlace ka K))
    (x : f → β) (v : B.HPlace ka K) :
    ∑ w : f, (if v = w.1 then x w else 0) = if h : v ∈ f then x ⟨v, h⟩ else 0 := by
  by_cases hv : v ∈ f
  · rw [dif_pos hv]
    have : ∀ w : f, (if v = w.1 then x w else 0) = if w = ⟨v, hv⟩ then x w else 0 := by
      intro w
      by_cases h : w = ⟨v, hv⟩
      · subst h; simp
      · rw [if_neg h, if_neg]; intro h'; exact h (Subtype.ext h'.symm)
    rw [Finset.sum_congr rfl (fun w _ => this w), Finset.sum_ite_eq']
    simp
  · rw [dif_neg hv]
    exact Finset.sum_eq_zero fun w _ => by
      rw [if_neg]; intro h; exact hv (h ▸ w.2)

end FunctionFieldLFunctionRoots
end G
end PadicSections

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem fD_mem (f : Finset (B.HPlace ka K)) (v : B.HPlace ka K) (hv : v ∈ f) :
    fD f v = 1 := by
  unfold fD
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq', if_pos hv]

theorem mul_residueLiftIdele_eq_sum_update (pi : B.HPlace ka K → Kˣ) (K0 : B.HDiv ka K) (f : Finset (B.HPlace ka K))
    (u : ∀ w : f, (PlaceResidueField ka K w.1)ˣ) :
    onF f (piE pi (-K0 - fD f) * residueLiftIdele f u) =
      ∑ w : f, Function.update (0 : B.HPlace ka K → K) w.1 ((pi w.1 : K) ^ (-(K0 w.1) - 1) * resLift w.1 (u w : PlaceResidueField ka K w.1)) := by
  funext v
  rw [Finset.sum_apply]
  simp only [Function.update_apply, Pi.zero_apply]
  rw [sum_subtype_ite_eq_dite f (fun w => (pi w.1 : K) ^ (-(K0 w.1) - 1) * resLift w.1 (u w : PlaceResidueField ka K w.1)) v]
  unfold onF
  by_cases hv : v ∈ f
  · rw [if_pos hv, dif_pos hv]
    simp only [Subgroup.coe_mul, Pi.mul_apply, Units.val_mul, piE, residueLiftIdele, dif_pos hv, Units.val_mk0,
      Finsupp.sub_apply, Finsupp.neg_apply, fD_mem f v hv, Units.val_zpow_eq_zpow_val]
  · rw [if_neg hv, dif_neg hv]

theorem addChar_map_finset_sum_padicAlgCl {ι : Type} (ψ : AddChar ka (PadicAlgCl l)) (s : Finset ι) (a : ι → ka) :
    ψ (∑ i ∈ s, a i) = ∏ i ∈ s, ψ (a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, AddChar.map_add_eq_mul, ih, Finset.prod_insert hi]

end FunctionFieldLFunctionRoots
end G
end PadicSections
