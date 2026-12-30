import AbelianVarieties.IsogenyEstimate.Assembly.AuxiliaryStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.F.TaylorEvaluationLemmas

open IsogenyEstimate IsogenyEstimate.F IsogenyEstimate.G Polynomial WeierstrassCurve.Affine

theorem veluDataCommutesFieldMap_proof : VeluDataCommutesFieldMap := by
  intro Om Om' _ _ _ _ _ _ φ l m hm C _
  have hm0 : ∀ P, m P = 0 → P = 0 := by
    intro P hP
    cases P with
    | zero => rfl
    | some x y h =>
      obtain ⟨h', e⟩ := hm x y h
      rw [e] at hP
      exact absurd hP (Point.some_ne_zero _)
  have hinj : Function.Injective m := (injective_iff_map_eq_zero m).2 hm0
  have hxc : ∀ P, xc (m P) = φ (xc P) := by
    intro P
    cases P with
    | zero =>
      have : m Point.zero = 0 := map_zero m
      rw [this]
      exact (map_zero φ).symm
    | some x y h =>
      obtain ⟨h', e⟩ := hm x y h
      rw [e]
      rfl
  have hset : Cstar (φ l) (C.map m) = m '' Cstar l C := by
    have h0 : Cstar (φ l) (C.map m) = ((C.map m : AddSubgroup _) : Set _) \ {0} := rfl
    rw [h0, AddSubgroup.coe_map, Set.image_sdiff hinj, Set.image_singleton, map_zero]
  have hfin : (Cstar l C).Finite := (Set.toFinite (C : Set _)).subset Set.sdiff_subset
  have hsum : ∀ (g : Om → Om) (g' : Om' → Om'), (∀ x, g' (φ x) = φ (g x)) →
      ∑ᶠ T ∈ Cstar (φ l) (C.map m), g' (xc T) = φ (∑ᶠ T ∈ Cstar l C, g (xc T)) := by
    intro g g' hg
    rw [hset, finsum_mem_image hinj.injOn]
    have := φ.toAddMonoidHom.map_finsum_mem (fun T => g (xc T)) hfin
    refine Eq.trans ?_ this.symm
    exact finsum_mem_congr rfl (fun T _ => by rw [hxc, hg]; rfl)
  have hord : ord (φ l) (C.map m) = ord l C :=
    Nat.card_congr (C.equivMapOfInjective m hinj).toEquiv.symm
  have hordc : ((ord (φ l) (C.map m) : ℕ) : Om') = φ (ord l C : Om) := by rw [hord, map_natCast]
  have hf : f (φ l) = (f l).map φ := by simp [f]
  have hfe : ∀ x, (f (φ l)).eval (φ x) = φ ((f l).eval x) := by
    intro x; rw [hf, eval_map, eval₂_at_apply]
  have hfd : ∀ x, (derivative (f (φ l))).eval (φ x) = φ ((derivative (f l)).eval x) := by
    intro x; rw [hf, derivative_map, eval_map, eval₂_at_apply]
  have ha2 : a2 (φ l) = φ (a2 l) := by simp [a2]
  have hsx : sx (φ l) (C.map m) = φ (sx l C) := by
    unfold sx; exact hsum (fun x => x) (fun x => x) (fun _ => rfl)
  have ht1 : t1 (φ l) (C.map m) = φ (t1 l C) := by
    unfold t1
    exact hsum (fun x => (derivative (f l)).eval x) (fun x => (derivative (f (φ l))).eval x) hfd
  have ht2 : t2 (φ l) (C.map m) = φ (t2 l C) := by
    unfold t2
    exact hsum (fun x => 2 * (f l).eval x + x * (derivative (f l)).eval x)
      (fun x => 2 * (f (φ l)).eval x + x * (derivative (f (φ l))).eval x)
      (fun x => by rw [map_add, map_mul, map_mul, hfe, hfd, map_ofNat])
  refine ⟨⟨hord, ?_, ?_, ?_⟩, hsx, ht1, ht2, by simp [g, ht1, ht2, ha2, map_ofNat, Polynomial.map_ofNat]⟩
  · intro i
    fin_cases i
    · simp [vel]
    · simp [vel, a, map_ofNat]
    · simp [vel, P, p, hsx, hordc, ha2, map_ofNat]
    · simp [vel, Q, ht1, hordc, ha2, map_ofNat]
    · simp [vel, R, ht1, ht2, hordc, ha2, map_ofNat]
  · unfold KernelXPolynomial
    rw [hset, finprod_mem_image hinj.injOn]
    have := (Polynomial.mapRingHom φ).toMonoidHom.map_finprod_mem (fun T => X - Polynomial.C (xc T)) hfin
    refine Eq.trans ?_ this.symm
    exact finprod_mem_congr rfl (fun T _ => by rw [hxc]; simp)
  · unfold V.gam
    rw [hset, finprod_mem_image hinj.injOn, map_mul]
    congr 1
    have := φ.toMonoidHom.map_finprod_mem (fun T => l / xc T ^ 2) hfin
    refine Eq.trans ?_ this.symm
    exact finprod_mem_congr rfl (fun T _ => by rw [hxc]; simp)


end IsogenyEstimate.F.TaylorEvaluationLemmas

namespace IsogenyEstimate.F

theorem veluDataCommutesFieldMap_holds : VeluDataCommutesFieldMap := TaylorEvaluationLemmas.veluDataCommutesFieldMap_proof

end IsogenyEstimate.F
