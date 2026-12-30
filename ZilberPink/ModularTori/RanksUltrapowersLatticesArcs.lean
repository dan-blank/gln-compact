import Mathlib
import ZilberPink.ModularTori.Defs
import ZilberPink.Modular.AxSchanuel.Rank
import ZilberPink.ModularCurves.GeneralField.DescentMain

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularTori.RanksUltrapowersArcs

open Filter ZilberPinkTori ZilberPinkModularCurves MvPolynomial
open ZilberPinkModular.Z (hyp AnalyticOnUnitIntervalAlgebra OpenUnitInterval starHom)

noncomputable section

section Rank

variable {C F : Type} [Field C] [Field F] [Algebra C F]

def clF (C : Type) {F : Type} [Field C] [Field F] [Algebra C F] (S : Set F) : IntermediateField C F :=
  (algebraicClosure (IntermediateField.adjoin C S) F).restrictScalars C

theorem mem_algClosureIn_iff {S : Set F} {a : F} : a ∈ clF C S ↔ IsAlgebraic (IntermediateField.adjoin C S) a :=
  mem_algebraicClosure_iff

theorem algClosureIn_eq_matroid_closure (S : Set F) : (clF C S : Set F) = (AlgebraicIndependent.matroid C F).closure S :=
  Set.ext fun a => mem_algClosureIn_iff.trans (ZilberPinkModular.S.R1Rank.mem_closure_iff S a).symm

theorem subset_algClosureIn (S : Set F) : S ⊆ clF C S := by
  rw [algClosureIn_eq_matroid_closure]
  exact (AlgebraicIndependent.matroid C F).subset_closure S (Set.subset_univ S)

theorem algClosureIn_le_of_subset {S S' : Set F} (h : S' ⊆ clF C S) : clF C S' ≤ clF C S := by
  intro a ha
  have ha' : a ∈ (clF C S' : Set F) := ha
  change a ∈ (clF C S : Set F)
  rw [algClosureIn_eq_matroid_closure] at h ha' ⊢
  exact Matroid.closure_subset_closure_of_subset_closure h ha'

theorem mem_algClosureIn_of_pow_mem {S : Set F} {a : F} {r : ℕ} (hr : 0 < r) (h : a ^ r ∈ clF C S) : a ∈ clF C S :=
  mem_algClosureIn_iff.2 ((mem_algClosureIn_iff.1 h).of_pow hr)

theorem mem_of_mul_eq {K : IntermediateField C F} {f p q : F} (hp : p ∈ K) (hq : q ∈ K) (hq0 : q ≠ 0)
    (h : f * q = p) : f ∈ K := by
  rw [eq_div_of_mul_eq hq0 h]
  exact K.div_mem hp hq

theorem trdeg_le_card_of_mem_closure {ι κ : Type} [Fintype κ] (x : ι → F) (g : κ → F) (h : ∀ i, x i ∈ clF C (Set.range g)) :
    td C x ≤ Fintype.card κ := by
  have h1 : Set.range x ⊆ (AlgebraicIndependent.matroid C F).closure (Set.range g) := by
    rw [← algClosureIn_eq_matroid_closure]
    exact Set.range_subset_iff.2 h
  have h2 : ZilberPinkModular.rk C (Set.range x) ≤ (Fintype.card κ : ℕ∞) :=
    (((AlgebraicIndependent.matroid C F).eRk_mono h1).trans
      ((AlgebraicIndependent.matroid C F).eRk_closure_eq _).le).trans ((Matroid.eRk_le_encard _ _).trans (by
        rw [← Set.image_univ]
        exact (Set.encard_image_le _ _).trans (by simp)))
  exact ENat.toNat_le_of_le_natCast h2

theorem card_le_trdeg_of_algebraicIndependent {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → F) (f : κ → ι)
    (h : AlgebraicIndependent C fun k => x (f k)) : Fintype.card κ ≤ td C x := by
  have h1 : (AlgebraicIndependent.matroid C F).Indep (Set.range fun k => x (f k)) := h.to_subtype_range
  have h2 : (Fintype.card κ : ℕ∞) ≤ ZilberPinkModular.rk C (Set.range x) := by
    refine le_trans (le_of_eq ?_) (h1.encard_le_eRk_of_subset (Set.range_subset_iff.2 fun k => ⟨f k, rfl⟩))
    rw [← Set.image_univ, h.injective.encard_image]
    simp
  have h3 : ZilberPinkModular.rk C (Set.range x) ≠ ⊤ :=
    ne_top_of_le_ne_top (Set.finite_range x).encard_lt_top.ne (Matroid.eRk_le_encard _ _)
  simpa [td] using ENat.toNat_le_toNat h2 h3

theorem trdeg_pos_of_not_isAlgebraic {ι : Type} [Fintype ι] (x : ι → F) {i : ι} (h : ¬ IsAlgebraic C (x i)) : 0 < td C x := by
  have := card_le_trdeg_of_algebraicIndependent x (fun _ : Unit => i) ((algebraicIndependent_singleton_iff ()).2 h)
  rwa [Fintype.card_unit] at this

end Rank

section Ultra

variable {C C' F F' : Type} [Field C] [Field C'] [Field F] [Field F'] [Algebra C F] [Algebra C' F']

def cst (F : Type) [Field F] : F →+* ZilberPinkModular.Z.Star F := (Germ.coeRingHom hyp).comp (Pi.constRingHom ℕ F)

end Ultra

end

end ModularTori.RanksUltrapowersArcs
