import Mathlib
noncomputable section
set_option linter.unusedSectionVars false
open Function Topology
open scoped Classical Pointwise
namespace ArtinAllFields.Top.StageAnnihilator
variable {Λ J G V V' V'' : Type} [CommRing Λ] [Fintype J] [Group G] [TopologicalSpace G]
  [AddCommGroup V] [Module Λ V] [AddCommGroup V'] [Module Λ V'] [AddCommGroup V''] [Module Λ V'']

theorem exists_cod {ι : V' →ₗ[Λ] V''} (inj : Injective ι) (l : V →ₗ[Λ] V'') (h : ∀ x, ∃ y, ι y = l x) :
    ∃ m : V →ₗ[Λ] V', ∀ x, ι (m x) = l x := by
  choose m hm using h
  exact ⟨⟨⟨m, fun _ _ => inj (by simp [hm])⟩, fun _ _ => inj (by simp [hm])⟩, hm⟩

theorem exists_factor {a : V →ₗ[Λ] V'} (ha : Surjective a) (b : V →ₗ[Λ] V'') (h : ∀ x, a x = 0 → b x = 0) :
    ∃ l : V' →ₗ[Λ] V'', ∀ x, l (a x) = b x :=
  ⟨(LinearMap.ker a).liftQ b h ∘ₗ (a.quotKerEquivOfSurjective ha).symm.toLinearMap, fun x => by
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.quotKerEquivOfSurjective_symm_apply]; rfl⟩

structure IsSch {M : Type} [Zero M] (H : Set G) (φ : G → M) : Prop where
  lc : IsLocallyConstant φ
  right : ∀ h ∈ H, ∀ g, φ (g * h) = φ g
  supp : ∃ C, IsCompact C ∧ ∀ g, φ g ≠ 0 → ∃ h ∈ H, g * h ∈ C

theorem finite_image {M : Type} {φ : G → M} (h : IsLocallyConstant φ) {C : Set G} (hC : IsCompact C) : (φ '' C).Finite := by
  let _ : TopologicalSpace M := ⊥
  have := discreteTopology_bot M
  exact (hC.image h.continuous).finite_of_discrete

theorem IsSch.finite {M : Type} [Zero M] {H : Set G} {φ : G → M} (h : IsSch H φ) : (Set.range φ).Finite := by
  obtain ⟨C, hC, d⟩ := h.supp
  refine ((finite_image h.lc hC).insert 0).subset (Set.range_subset_iff.2 fun g => or_iff_not_imp_left.2 fun e => ?_)
  obtain ⟨x, hx, m⟩ := d g e
  exact ⟨_, m, h.right x hx g⟩

variable (G) in
structure Factors (Y : J → Type) [∀ j, Group (Y j)] [∀ j, TopologicalSpace (Y j)] where
  cmp : G →* ∀ j, Y j
  loc : (∀ j, Y j) →* G
  cmp_loc : ∀ y, cmp (loc y) = y
  comm : ∀ g y, cmp g = 1 → g * loc y = loc y * g
  cont_cmp : Continuous cmp
  cont_loc : Continuous loc

variable {Y M M' M'' : J → Type} [∀ j, Group (Y j)] [∀ j, TopologicalSpace (Y j)] [∀ j, AddCommGroup (M j)] [∀ j, Module Λ (M j)]
  [∀ j, AddCommGroup (M' j)] [∀ j, Module Λ (M' j)] [∀ j, AddCommGroup (M'' j)] [∀ j, Module Λ (M'' j)] (D : Factors G Y)
namespace Factors
attribute [simp] cmp_loc
def off : G →* G := .mk' (fun g => g * (D.loc (D.cmp g))⁻¹) fun a b => by
  have := D.comm (b * (D.loc (D.cmp b))⁻¹) (D.cmp a)⁻¹ (by simp)
  simpa [mul_assoc] using this
@[simp] theorem cmp_off (g : G) : D.cmp (D.off g) = 1 := by simp [off]
@[simp] theorem off_loc (y) : D.off (D.loc y) = 1 := by simp [off]
@[simp] theorem off_mul_loc (g : G) : D.off g * D.loc (D.cmp g) = g := by simp [off]
@[simp] theorem off_off (g : G) : D.off (D.off g) = D.off g := by simpa using D.off_mul_loc (D.off g)
def pure (φ : ∀ j, Y j → Λ) (F : G → Λ) (g : G) : Λ := (∏ j, φ j (D.cmp g j)) * F (D.off g)
end Factors

structure IsTens (k : ∀ j, M j →ₗ[Λ] Y j → Λ) (O : Set (G → Λ)) (ι : V →ₗ[Λ] G → Λ) : Prop where
  loc : ∀ j, Injective (k j)
  inj : Injective ι
  mem : ∀ F ∈ O, ∀ φ : ∀ j, M j, ∃ v, ι v = D.pure (fun j => k j (φ j)) F
  span : ∀ P : Submodule Λ V, (∀ v (φ : ∀ j, M j), ∀ F ∈ O, ι v = D.pure (fun j => k j (φ j)) F → v ∈ P) → ∀ v, v ∈ P

variable {D} {k : ∀ j, M j →ₗ[Λ] Y j → Λ} {k' : ∀ j, M' j →ₗ[Λ] Y j → Λ} {k'' : ∀ j, M'' j →ₗ[Λ] Y j → Λ} {O : Set (G → Λ)}
  {ι : V →ₗ[Λ] G → Λ} {ι' : V' →ₗ[Λ] G → Λ} {ι'' : V'' →ₗ[Λ] G → Λ} {H : ∀ j, Set (Y j)}

theorem sum_prod_eq_zero (hk : ∀ j, Injective (k j)) {α : Type} (s : Finset α) (φ : α → ∀ j, M j) (l : ∀ j, M j →ₗ[Λ] Λ) (t : Finset J)
    (c : α → Λ) (h : ∀ y : ∀ j, Y j, ∑ a ∈ s, c a * ∏ j ∈ t, k j (φ a j) (y j) = 0) : ∑ a ∈ s, c a * ∏ j ∈ t, l j (φ a j) = 0 := by
  induction t using Finset.induction generalizing c with
  | empty => simpa using h 1
  | insert i t hi ih =>
    simp only [Finset.prod_insert hi, ← mul_assoc] at h ⊢
    refine ih _ fun y => ?_
    have : ∑ a ∈ s, (c a * ∏ j ∈ t, k j (φ a j) (y j)) • φ a i = 0 := hk i (funext fun x => by
      simp only [map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (h (update y i x))
      rw [update_self, mul_right_comm]
      exact congrArg _ (Finset.prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_of_not_mem hj hi)]))
    simpa [mul_right_comm] using congrArg (l i) this

namespace IsTens
variable (h : IsTens D k O ι) (h' : IsTens D k' O ι') (h'' : IsTens D k'' O ι'') (L : ∀ j, M j →ₗ[Λ] M' j)

include h in
theorem ext {A B : V →ₗ[Λ] V'} (e : ∀ v (φ : ∀ j, M j) F, ι v = D.pure (fun j => k j (φ j)) F → A v = B v) (v : V) : A v = B v :=
  h.span (LinearMap.eqLocus A B) (fun v φ F _ => e v φ F) v

include h h' in
theorem exists_map : ∃ m : V →ₗ[Λ] V', ∀ v (φ : ∀ j, M j) F, ι v = D.pure (fun j => k j (φ j)) F →
    ι' (m v) = D.pure (fun j => k' j (L j (φ j))) F := by
  let α := {x : V × (∀ j, M j) × (G → Λ) // ι x.1 = D.pure (fun j => k j (x.2.1 j)) x.2.2}
  let a := Finsupp.linearCombination Λ fun x : α => x.1.1
  obtain ⟨l, hl⟩ := exists_factor (a := a) (h.span (LinearMap.range a) fun v φ F _ e => ⟨.single ⟨(v, φ, F), e⟩ 1, by simp [a]⟩)
    (Finsupp.linearCombination Λ fun x : α => D.pure (fun j => k' j (L j (x.1.2.1 j))) x.1.2.2) fun c hc => funext fun g => by
      have e (x : α) := x.2
      have := sum_prod_eq_zero h.loc c.support (fun x => x.1.2.1) (fun j => LinearMap.proj (D.cmp g j) ∘ₗ k' j ∘ₗ L j) .univ
        (fun x => c x * x.1.2.2 (D.off g)) fun y => by
          have := congrFun (congrArg ι hc) (D.off g * D.loc y)
          simpa [a, Finsupp.linearCombination_apply, Finsupp.sum, e, Factors.pure, ← mul_assoc, mul_right_comm] using this
      simpa [Finsupp.linearCombination_apply, Finsupp.sum, Factors.pure, ← mul_assoc, mul_right_comm] using this
  have (v) (φ : ∀ j, M j) (F) (e : ι v = D.pure (fun j => k j (φ j)) F) : l v = D.pure (fun j => k' j (L j (φ j))) F := by
    simpa [a] using hl (.single ⟨(v, φ, F), e⟩ 1)
  obtain ⟨m, hm⟩ := exists_cod h'.inj l (h.span ((LinearMap.range ι').comap l) fun v φ F hF e => by
    rw [Submodule.mem_comap, this v φ F e]; exact h'.mem F hF _)
  exact ⟨m, by simpa only [hm]⟩

def map : V →ₗ[Λ] V' := (h.exists_map h' L).choose

theorem map_pure {v : V} {φ : ∀ j, M j} {F} (e : ι v = D.pure (fun j => k j (φ j)) F) :
    ι' (h.map h' L v) = D.pure (fun j => k' j (L j (φ j))) F := (h.exists_map h' L).choose_spec v φ F e

attribute [irreducible] map

theorem map_id {L : ∀ j, M j →ₗ[Λ] M j} (e : ∀ j x, L j x = x) (v : V) : h.map h L v = v :=
  h.ext (B := .id) (fun v φ F hv => h.inj (by simp [h.map_pure h L hv, e, hv])) v

theorem map_map (L' : ∀ j, M' j →ₗ[Λ] M'' j) (v : V) : h'.map h'' L' (h.map h' L v) = h.map h'' (fun j => L' j ∘ₗ L j) v :=
  h.ext (A := h'.map h'' L' ∘ₗ h.map h' L)
    (fun _ _ _ hv => h''.inj ((h'.map_pure h'' L' (h.map_pure h' L hv)).trans (h.map_pure h'' (fun j => L' j ∘ₗ L j) hv).symm)) v

variable {T : V →ₗ[Λ] V} {T' : V' →ₗ[Λ] V'}

end IsTens
end ArtinAllFields.Top.StageAnnihilator
