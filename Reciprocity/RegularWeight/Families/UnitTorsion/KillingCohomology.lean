import Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.Statements
import Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
section

open ChangeOfWeight ChangeOfWeight.CochainCone

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CohomologyKillingQuotient
section
variable {T : Type} [CommRing T]
def SendsCocyclesToCoboundaries (C : NonnegCochainComplex T) (j : ℕ) (b : T) : Prop := ∀ v, C.d j v = 0 → b • v ∈ C.B j
theorem kilZ_iff_forall_smul_eq_zero (C : NonnegCochainComplex T) (j : ℕ) (b : T) : SendsCocyclesToCoboundaries C j b ↔ ∀ x : ComplexCohomology C j, b • x = 0 := by
  constructor
  · intro h x
    obtain ⟨v, hv, rfl⟩ := exists_eq_hcls C j x
    exact (hcls_eq_zero_iff C j (b • v) (by rw [map_smul, hv, smul_zero])).2 (h v hv)
  · intro h v hv
    exact (hcls_eq_zero_iff C j (b • v) (by rw [map_smul, hv, smul_zero])).1 (h (cocycleClass C j v hv))
theorem SendsCocyclesToCoboundaries.mul {C : NonnegCochainComplex T} {j : ℕ} {b : T} (h : SendsCocyclesToCoboundaries C j b) (c : T) : SendsCocyclesToCoboundaries C j (c * b) := fun v hv => by
  rw [mul_smul]; exact Submodule.smul_mem _ _ (h v hv)
theorem dB0 (C : NonnegCochainComplex T) (j : ℕ) (v : C.X j) (h : v ∈ C.B j) : C.d j v = 0 := by
  cases j with
  | zero => rw [(Submodule.mem_bot T).1 h, map_zero]
  | succ k => obtain ⟨w, rfl⟩ := h; exact C.dd k w
theorem exists_coboundary_lift₂ {Y E : NonnegCochainComplex T} (π : NonnegCochainMap Y E) (hs : ∀ j, Function.Surjective (π.f j)) (j : ℕ) (v : E.X j) (h : v ∈ E.B j) :
    ∃ w ∈ Y.B j, π.f j w = v := by
  cases j with
  | zero => exact ⟨0, Submodule.zero_mem _, by rw [(Submodule.mem_bot T).1 h, map_zero]⟩
  | succ k =>
    obtain ⟨w, rfl⟩ := h
    obtain ⟨u, rfl⟩ := hs k w
    exact ⟨Y.d k u, ⟨u, rfl⟩, π.comm k u⟩
theorem SendsCocyclesToCoboundaries.retract {C C' : NonnegCochainComplex T} (f : NonnegCochainMap C C') (g : NonnegCochainMap C' C) (h : ∀ j v, g.f j (f.f j v) = v) {j : ℕ} {b : T}
    (hk : SendsCocyclesToCoboundaries C' j b) : SendsCocyclesToCoboundaries C j b := fun v hv => by
  have := hom_b C' g j _ (hk (f.f j v) (by rw [← f.comm, hv, map_zero]))
  rwa [map_smul, h] at this
theorem cone_d (C : NonnegCochainComplex T) (x : T) (j : ℕ) (a : C.X j) (c : C.shX j) :
    (C.cone (mulC C x)).d j (a, c) = (C.d j a, ofX C j (x • a + shiftedDifferential C j c)) := rfl
theorem cone_mem (C : NonnegCochainComplex T) (x : T) (k : ℕ) (a : C.X (k + 1)) (c : C.X k) :
    ((a, c) : (C.cone (mulC C x)).X (k + 1)) ∈ (C.cone (mulC C x)).B (k + 1) ↔
      ∃ a', C.d k a' = a ∧ c - x • a' ∈ C.B k := by
  constructor
  · rintro ⟨⟨a', c'⟩, h⟩
    have h2 : x • a' + shiftedDifferential C k c' = c := congrArg Prod.snd h
    exact ⟨a', congrArg Prod.fst h, by rw [← h2, add_sub_cancel_left]; exact shiftedDifferential_mem_boundary C k c'⟩
  · rintro ⟨a', rfl, h⟩
    obtain ⟨c', hc⟩ := exists_shiftedDifferential_eq_neg C k _ (Submodule.neg_mem _ h)
    refine ⟨(a', c'), Prod.ext rfl ?_⟩
    show x • a' + shiftedDifferential C k c' = c
    rw [hc]; abel
theorem mem_cone_coboundaries_zero (C : NonnegCochainComplex T) (x : T) (v : (C.cone (mulC C x)).X 0) (h : v.1 = 0) : v ∈ (C.cone (mulC C x)).B 0 :=
  (Submodule.mem_bot T).2 (Prod.ext h rfl)
theorem cone_cyc (C : NonnegCochainComplex T) (x : T) (k : ℕ) (a : C.X (k + 1)) (c : C.X k)
    (h : (C.cone (mulC C x)).d (k + 1) (a, c) = 0) : C.d (k + 1) a = 0 ∧ x • a = C.d k c :=
  ⟨congrArg Prod.fst h, by
    have h2 : x • a + -C.d k c = 0 := congrArg Prod.snd h
    rwa [← sub_eq_add_neg, sub_eq_zero] at h2⟩
theorem cone_sendsCocyclesToCoboundaries_mul (C : NonnegCochainComplex T) (x : T) (j : ℕ) (b b' : T) (h : SendsCocyclesToCoboundaries C j b) (h' : ∀ k, j = k + 1 → SendsCocyclesToCoboundaries C k b') :
    SendsCocyclesToCoboundaries (C.cone (mulC C x)) j (b' * b) := by
  rintro ⟨a, c⟩ hv
  cases j with
  | zero =>
    refine mem_cone_coboundaries_zero C x _ ?_
    show (b' * b) • a = 0
    rw [mul_smul, (Submodule.mem_bot T).1 (h a (congrArg Prod.fst hv)), smul_zero]
  | succ k =>
    obtain ⟨h1, h2⟩ := cone_cyc C x k a c hv
    obtain ⟨a', ha⟩ := h a h1
    refine (cone_mem C x k ((b' * b) • a) ((b' * b) • toX C k c)).2 ⟨b' • a', by rw [map_smul, ha, mul_smul], ?_⟩
    have := h' k rfl (b • toX C k c - x • a') (by
      rw [map_sub, map_smul, map_smul, ha, smul_comm x b, h2]; exact sub_self _)
    rwa [smul_sub, ← mul_smul, smul_comm b' x] at this
theorem cone_div (C : NonnegCochainComplex T) (x : T) (j : ℕ) (b : T) (h : SendsCocyclesToCoboundaries (C.cone (mulC C x)) (j + 1) b) (v : C.X j) (hv : C.d j v = 0) :
    ∃ a, C.d j a = 0 ∧ b • v - x • a ∈ C.B j := by
  have := h (0, v) (Prod.ext (map_zero (C.d (j + 1))) (by
    show x • (0 : C.X (j + 1)) + -C.d j v = 0
    rw [hv]; simp))
  obtain ⟨a, h1, h2⟩ := (cone_mem C x j (b • 0) (b • v)).1 this
  exact ⟨a, by rw [h1, smul_zero], h2⟩

variable {Y E : NonnegCochainComplex T} {π : NonnegCochainMap Y E} {r N : T}
end
end CohomologyKillingQuotient
end Classicality
end
end
section

open ChangeOfWeight ChangeOfWeight.CochainCone

noncomputable section
namespace Classicality
namespace ConeClassKilling

theorem cohomologyClass_congr₂ {S : Type} [CommRing S] (C : NonnegCochainComplex S) (j : ℕ) (v w : C.X j) (e : v = w) (hv : C.d j v = 0)
    (hw : C.d j w = 0) : cocycleClass C j v hv = cocycleClass C j w hw := by
  subst e; rfl

theorem gam_nat {S : Type} [CommRing S] {C C' : NonnegCochainComplex S} {φ : NonnegCochainMap C C} {φ' : NonnegCochainMap C' C'} (F : NonnegCochainMap C C')
    (h : ∀ j v, F.f j (φ.f j v) = φ'.f j (F.f j v)) (j : ℕ) (y : C.H j) :
    (NonnegCochainMap.coneMap F h).hmap (j + 1) (gam C φ j y) = gam C' φ' j (F.hmap j y) := by
  obtain ⟨v, hv, rfl⟩ := exists_eq_hcls C j y
  rw [gam_cls, hmap_cocycleClass, hmap_cocycleClass, gam_cls]
  apply cohomologyClass_congr₂
  show ((F.f (j + 1)) 0, F.f j v) = ((0 : C'.X (j + 1)), F.f j v)
  rw [map_zero]

theorem cone_kill {S : Type} [CommRing S] {C C' : NonnegCochainComplex S} {φ : NonnegCochainMap C C} {φ' : NonnegCochainMap C' C'} (F : NonnegCochainMap C C')
    (h : ∀ j v, F.f j (φ.f j v) = φ'.f j (F.f j v)) (j : ℕ) (g b : S) (hg : ∀ x : C.H (j + 1), g • x = 0)
    (hb : ∀ x : C.H j, b • F.hmap j x = 0) (x : (C.cone φ).H (j + 1)) :
    (g * b) • (NonnegCochainMap.coneMap F h).hmap (j + 1) x = 0 := by
  have h1 : g • x ∈ LinearMap.ker ((proj C φ).hmap (j + 1)) := by
    rw [LinearMap.mem_ker, map_smul]; exact hg _
  rw [← ex3] at h1
  obtain ⟨y, hy⟩ := h1
  rw [mul_comm, mul_smul, ← map_smul, ← hy, gam_nat, ← map_smul, hb, map_zero]

end ConeClassKilling

end Classicality
end
end
