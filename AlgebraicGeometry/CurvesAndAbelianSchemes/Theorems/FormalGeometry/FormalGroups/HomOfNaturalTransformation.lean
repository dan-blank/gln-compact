import ForMathlib.Compatibility.Statements
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.FormalGroup.Points
import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.FormalGeometry.FormalGroups.GroupLawOfFunctor
section
namespace FermatProofs.S_MvFormalGroup_existsUnique_hom_apply_eq_adicEval_of_natural_of_isNilpotent

set_option autoImplicit false

noncomputable section

open MvPowerSeries

universe u v w z

namespace MvFormalGroup
p2m_export "MvFormalGroup" "hasSubst_toPowerSeries Hom map mk toPowerSeries constantCoeff_eq_zero Hom.ext adicEval adicEval_coe adicEval_X coe_adicEvalAlgHom adicEval_subst map_adicEval hasSubst_elim"
namespace NilAdicEval
p2m_open "MvFormalGroup"

variable {R : Type u} [CommRing R] {C : Type v} [CommRing C] [Algebra R C] {σ : Type w}

open FermatProofs.S_MvFormalGroup_existsUnique_isComm_and_apply_eq_adicEval_of_natural_of_isNilpotent.MvFormalGroup.NilAdicEval (adicEval_eq_sum le_degree_of_not_mem_Iic)
theorem adicEval_mem [Finite σ] (J : Ideal C) (hJ : IsNilpotent J) {x : σ → C} (hx : ∀ s, x s ∈ J)
    {f : MvPowerSeries σ R} (hf : f.constantCoeff = 0) : adicEval J x f ∈ J := by
  classical
  have := Fintype.ofFinite σ
  obtain ⟨N, hN⟩ := hJ
  replace hN : J ^ N = ⊥ := hN
  rw [adicEval_eq_sum J hN hx f _ (le_degree_of_not_mem_Iic N)]
  refine Ideal.sum_mem _ fun d _ => ?_
  by_cases hd : d = 0
  · subst hd
    simp [hf]
  · obtain ⟨s, hs⟩ : ∃ s, d s ≠ 0 := by
      by_contra h
      push Not at h
      exact hd (Finsupp.ext fun s => by simpa using h s)
    refine Ideal.mul_mem_left _ _ ?_
    rw [Finsupp.prod]
    have hs' : s ∈ d.support := Finsupp.mem_support_iff.mpr hs
    rw [← Finset.mul_prod_erase _ _ hs']
    refine Ideal.mul_mem_right _ _ ?_
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hs
    rw [hk, pow_succ]
    exact Ideal.mul_mem_left _ _ (hx s)

end MvFormalGroup.NilAdicEval

namespace NilYoneda

end NilYoneda

namespace NilYoneda

variable {R : Type u} [CommRing R] {σ : Type} [Fintype σ] [DecidableEq σ]

end NilYoneda

namespace NilYonedaHom

p2m_open "FermatProofs.S_MvFormalGroup_existsUnique_hom_apply_eq_adicEval_of_natural_of_isNilpotent.NilYoneda MvFormalGroup FermatProofs.S_MvFormalGroup_existsUnique_hom_apply_eq_adicEval_of_natural_of_isNilpotent.MvFormalGroup"

variable {R : Type u} [CommRing R] {d h : ℕ}

variable (F : MvFormalGroup d R) (G : MvFormalGroup h R)
  (t : ∀ (C : Type u) [CommRing C] [Algebra R C], Ideal C → (Fin d → C) → (Fin h → C))
  (ht_mem : ∀ (C : Type u) [CommRing C] [Algebra R C] (J : Ideal C), IsNilpotent J →
    ∀ x : Fin d → C, (∀ j, x j ∈ J) → ∀ i, t C J x i ∈ J)
  (ht_nat : ∀ (C C' : Type u) [CommRing C] [Algebra R C] [CommRing C'] [Algebra R C']
    (J : Ideal C) (J' : Ideal C'), IsNilpotent J → IsNilpotent J' →
    ∀ φ : C →ₐ[R] C', (∀ s ∈ J, φ s ∈ J') →
      ∀ x : Fin d → C, (∀ j, x j ∈ J) → t C' J' (φ ∘ x) = φ ∘ t C J x)
  (ht_add : ∀ (C : Type u) [CommRing C] [Algebra R C] (J : Ideal C), IsNilpotent J →
    ∀ x y : Fin d → C, (∀ j, x j ∈ J) → (∀ j, y j ∈ J) →
      t C J (fun i => MvFormalGroup.adicEval J (Sum.elim x y) (F.toPowerSeries i)) =
        fun i => MvFormalGroup.adicEval J (Sum.elim (t C J x) (t C J y)) (G.toPowerSeries i))

def comp (i : Fin h) : ∀ (C : Type u) [CommRing C] [Algebra R C], Ideal C → (Fin d → C) → C :=
  fun C _ _ J x => t C J x i

include ht_nat in
theorem comp_nat (i : Fin h) : ∀ (C C' : Type u) [CommRing C] [Algebra R C] [CommRing C'] [Algebra R C']
    (J : Ideal C) (J' : Ideal C'), IsNilpotent J → IsNilpotent J' →
    ∀ φ : C →ₐ[R] C', (∀ s ∈ J, φ s ∈ J') →
      ∀ x : Fin d → C, (∀ j, x j ∈ J) → comp t i C' J' (φ ∘ x) = φ (comp t i C J x) := by
  intro C C' _ _ _ _ J J' hJ hJ' φ hφ x hx
  exact congrFun (ht_nat C C' J J' hJ hJ' φ hφ x hx) i

open FermatProofs.S_MvFormalGroup_existsUnique_isComm_and_apply_eq_adicEval_of_natural_of_isNilpotent.NilYoneda (series)
def homSeries (i : Fin h) : MvPowerSeries (Fin d) R := series (comp t i)

open FermatProofs.S_MvFormalGroup_existsUnique_isComm_and_apply_eq_adicEval_of_natural_of_isNilpotent.NilYoneda (apply_eq_adicEval_series)
include ht_nat in
theorem apply_eq_adicEval_homSeries (C : Type u) [CommRing C] [Algebra R C] (J : Ideal C)
    (hJ : IsNilpotent J) (x : Fin d → C) (hx : ∀ j, x j ∈ J) (i : Fin h) :
    t C J x i = MvFormalGroup.adicEval J x (homSeries t i) :=
  apply_eq_adicEval_series (comp t i) (comp_nat t ht_nat i) C J hJ x hx

open FermatProofs.S_MvFormalGroup_existsUnique_isComm_and_apply_eq_adicEval_of_natural_of_isNilpotent.NilYonedaLaw (adicEval_bot_zero)
include ht_mem ht_nat in
theorem constantCoeff_homSeries (i : Fin h) : constantCoeff (homSeries t i) = 0 := by
  have h1 := apply_eq_adicEval_homSeries t ht_nat R (⊥ : Ideal R) ⟨1, by rw [pow_one]; rfl⟩ 0
    (fun _ => Submodule.zero_mem _) i
  rw [adicEval_bot_zero] at h1
  have h2 := ht_mem R (⊥ : Ideal R) ⟨1, by rw [pow_one]; rfl⟩ 0 (fun _ => Submodule.zero_mem _) i
  rw [h1, Submodule.mem_bot] at h2
  exact h2

open FermatProofs.S_MvFormalGroup_existsUnique_isComm_and_apply_eq_adicEval_of_natural_of_isNilpotent (MvFormalGroup.NilAdicEval.isAdicComplete_of_isNilpotent)
open FermatProofs.S_MvFormalGroup_existsUnique_isComm_and_apply_eq_adicEval_of_natural_of_isNilpotent.NilYoneda (TestRing eq_of_forall_adicEval_variableClass_eq isNilpotent_testIdeal testIdeal variableClass_mem_testIdeal xbar)
include ht_mem ht_nat ht_add in

theorem subst_eq_homSeries (i : Fin h) :
    subst F.toPowerSeries (homSeries t i) =
      subst
        (Sum.elim
          (fun j => subst (fun l => (X (Sum.inl l) : MvPowerSeries (Fin d ⊕ Fin d) R)) (homSeries t j))
          fun j => subst (fun l => (X (Sum.inr l) : MvPowerSeries (Fin d ⊕ Fin d) R)) (homSeries t j))
        (G.toPowerSeries i) := by
  classical
  apply eq_of_forall_adicEval_variableClass_eq
  intro N

  set C := TestRing R (Fin d ⊕ Fin d) N
  set J := testIdeal R (Fin d ⊕ Fin d) N
  set z := xbar R (Fin d ⊕ Fin d) N
  have hJ : IsNilpotent J := isNilpotent_testIdeal N
  have : IsAdicComplete J C := MvFormalGroup.NilAdicEval.isAdicComplete_of_isNilpotent J hJ
  have hz : ∀ s, z s ∈ J := variableClass_mem_testIdeal N
  have hzr : ∀ s, z s ∈ J.radical := fun s => Ideal.le_radical (hz s)
  let x : Fin d → C := fun j => z (Sum.inl j)
  let y : Fin d → C := fun j => z (Sum.inr j)
  have hx : ∀ j, x j ∈ J := fun j => hz _
  have hy : ∀ j, y j ∈ J := fun j => hz _
  have hzxy : Sum.elim x y = z := by
    funext s; rcases s with j | j <;> rfl

  have hψ0 : ∀ j, constantCoeff (homSeries t j) = 0 := constantCoeff_homSeries t ht_mem ht_nat
  have hw : ∀ j, MvFormalGroup.adicEval J z (F.toPowerSeries j) ∈ J := fun j =>
    MvFormalGroup.NilAdicEval.adicEval_mem J hJ hz (F.constantCoeff_eq_zero j)
  have lhs : MvFormalGroup.adicEval J z (subst F.toPowerSeries (homSeries t i)) =
      MvFormalGroup.adicEval J (Sum.elim (t C J x) (t C J y)) (G.toPowerSeries i) := by
    rw [MvFormalGroup.adicEval_subst J hzr F.hasSubst_toPowerSeries,
      ← apply_eq_adicEval_homSeries t ht_nat C J hJ _ hw i]
    have := congrFun (ht_add C J hJ x y hx hy) i
    rw [hzxy] at this
    exact this

  have hl : HasSubst (fun l : Fin d => (X (Sum.inl l) : MvPowerSeries (Fin d ⊕ Fin d) R)) :=
    hasSubst_of_constantCoeff_zero fun l => constantCoeff_X _
  have hr : HasSubst (fun l : Fin d => (X (Sum.inr l) : MvPowerSeries (Fin d ⊕ Fin d) R)) :=
    hasSubst_of_constantCoeff_zero fun l => constantCoeff_X _
  have hU : ∀ j, (subst (fun l : Fin d => (X (Sum.inl l) : MvPowerSeries (Fin d ⊕ Fin d) R))
      (homSeries t j)).constantCoeff = 0 := fun j =>
    constantCoeff_subst_eq_zero hl (fun l => constantCoeff_X _) (hψ0 j)
  have hV : ∀ j, (subst (fun l : Fin d => (X (Sum.inr l) : MvPowerSeries (Fin d ⊕ Fin d) R))
      (homSeries t j)).constantCoeff = 0 := fun j =>
    constantCoeff_subst_eq_zero hr (fun l => constantCoeff_X _) (hψ0 j)
  have hxa : (fun l => MvFormalGroup.adicEval J z (X (Sum.inl l) : MvPowerSeries (Fin d ⊕ Fin d) R)) = x :=
    funext fun l => MvFormalGroup.adicEval_X _ _ _
  have hyb : (fun l => MvFormalGroup.adicEval J z (X (Sum.inr l) : MvPowerSeries (Fin d ⊕ Fin d) R)) = y :=
    funext fun l => MvFormalGroup.adicEval_X _ _ _
  have hin1 : (fun j => MvFormalGroup.adicEval J z
      (subst (fun l : Fin d => (X (Sum.inl l) : MvPowerSeries (Fin d ⊕ Fin d) R)) (homSeries t j)))
      = t C J x := by
    funext j
    rw [MvFormalGroup.adicEval_subst J hzr hl, hxa, ← apply_eq_adicEval_homSeries t ht_nat C J hJ x hx j]
  have hin2 : (fun j => MvFormalGroup.adicEval J z
      (subst (fun l : Fin d => (X (Sum.inr l) : MvPowerSeries (Fin d ⊕ Fin d) R)) (homSeries t j)))
      = t C J y := by
    funext j
    rw [MvFormalGroup.adicEval_subst J hzr hr, hyb, ← apply_eq_adicEval_homSeries t ht_nat C J hJ y hy j]
  have rhs : MvFormalGroup.adicEval J z (subst
        (Sum.elim
          (fun j => subst (fun l => (X (Sum.inl l) : MvPowerSeries (Fin d ⊕ Fin d) R)) (homSeries t j))
          fun j => subst (fun l => (X (Sum.inr l) : MvPowerSeries (Fin d ⊕ Fin d) R)) (homSeries t j))
        (G.toPowerSeries i)) =
      MvFormalGroup.adicEval J (Sum.elim (t C J x) (t C J y)) (G.toPowerSeries i) := by
    rw [MvFormalGroup.adicEval_subst J hzr (MvFormalGroup.hasSubst_elim hU hV)]
    congr 1
    funext s
    rcases s with j | j
    · exact congrFun hin1 j
    · exact congrFun hin2 j
  rw [lhs, rhs]

def hom : MvFormalGroup.Hom F G where
  toPowerSeries := homSeries t
  constantCoeff_eq_zero := constantCoeff_homSeries t ht_mem ht_nat
  subst_eq := subst_eq_homSeries F G t ht_mem ht_nat ht_add

end NilYonedaHom

open FermatProofs.S_MvFormalGroup_existsUnique_isComm_and_apply_eq_adicEval_of_natural_of_isNilpotent.NilYoneda (TestRing eq_series_of_forall_variableClass isNilpotent_testIdeal testIdeal variableClass_mem_testIdeal xbar)
open NilYoneda NilYonedaHom in
theorem _root_.MvFormalGroup.existsUnique_hom_apply_eq_adicEval_of_natural_of_isNilpotent
    {R : Type u} [CommRing R] {d h : ℕ} (F : MvFormalGroup d R) (G : MvFormalGroup h R)
    (t : ∀ (C : Type u) [CommRing C] [Algebra R C], Ideal C → (Fin d → C) → (Fin h → C))
    (ht_mem : ∀ (C : Type u) [CommRing C] [Algebra R C] (J : Ideal C), IsNilpotent J →
      ∀ x : Fin d → C, (∀ j, x j ∈ J) → ∀ i, t C J x i ∈ J)
    (ht_nat : ∀ (C C' : Type u) [CommRing C] [Algebra R C] [CommRing C'] [Algebra R C']
      (J : Ideal C) (J' : Ideal C'), IsNilpotent J → IsNilpotent J' →
      ∀ φ : C →ₐ[R] C', (∀ s ∈ J, φ s ∈ J') →
        ∀ x : Fin d → C, (∀ j, x j ∈ J) → t C' J' (φ ∘ x) = φ ∘ t C J x)
    (ht_add : ∀ (C : Type u) [CommRing C] [Algebra R C] (J : Ideal C), IsNilpotent J →
      ∀ x y : Fin d → C, (∀ j, x j ∈ J) → (∀ j, y j ∈ J) →
        t C J (fun i => MvFormalGroup.adicEval J (Sum.elim x y) (F.toPowerSeries i)) =
          fun i => MvFormalGroup.adicEval J (Sum.elim (t C J x) (t C J y)) (G.toPowerSeries i)) :
    ∃! ψ : MvFormalGroup.Hom F G,
      ∀ (C : Type u) [CommRing C] [Algebra R C] (J : Ideal C), IsNilpotent J →
        ∀ x : Fin d → C, (∀ j, x j ∈ J) →
          ∀ i, t C J x i = MvFormalGroup.adicEval J x (ψ.toPowerSeries i) := by
  classical
  refine ⟨hom F G t ht_mem ht_nat ht_add, fun C _ _ J hJ x hx i =>
    apply_eq_adicEval_homSeries t ht_nat C J hJ x hx i, ?_⟩
  intro ψ' hψ'
  apply MvFormalGroup.Hom.ext
  funext i
  show ψ'.toPowerSeries i = homSeries t i
  exact eq_series_of_forall_variableClass (NilYonedaHom.comp t i) (comp_nat t ht_nat i) _ fun N =>
    hψ' (TestRing R (Fin d) N) (testIdeal R (Fin d) N) (isNilpotent_testIdeal N) (xbar R (Fin d) N)
      (variableClass_mem_testIdeal N) i

end
end S_MvFormalGroup_existsUnique_hom_apply_eq_adicEval_of_natural_of_isNilpotent
end FermatProofs
end
