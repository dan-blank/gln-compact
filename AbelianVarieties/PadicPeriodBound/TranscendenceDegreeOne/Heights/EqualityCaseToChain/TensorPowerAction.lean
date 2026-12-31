import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Parts.Part13
import AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionTower.Main

open Matrix Fintype Polynomial
noncomputable section
namespace TranscendenceDegreeOne.E.FG
open Classical MumfordTateTateForms MumfordTateTateForms.LG

variable {K₀ : IntermediateField ℚ ℂ} {n g N : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} (T : Tow Φ K N) [NeZero N]
variable {δ J : ℕ} [NeZero J] {S C : Type} [CommRing S]
def ix (s : Fin (2 * δ) → Fin (g + g)) : (Uz δ).σ g δ := ⟨(Fin.snoc (α := fun _ => Option _) (some ∘ s) none, ⟨δ, by omega⟩), rfl, fun t => by
  refine Fin.lastCases ?_ (fun t => ?_) t <;> simp⟩
theorem tensor_apply_index (v : TensorCoordinates₂ g δ S) (s) : tn v (ix s) = v s := by simp [tn, ix]
theorem tensorIndex_bijective : Function.Bijective (ix (g := g) (δ := δ)) := ⟨fun s s' h => funext fun t => by
  simpa [ix] using congrArg (fun α => α.1.1 t.castSucc) h, fun α => ⟨fun t => (α.1.1 t.castSucc).get ((α.2.2 _).2 t.2), Subtype.ext (Prod.ext (funext fun t => by
    refine Fin.lastCases ?_ (fun t => by simp [ix]) t
    have := α.2.2 (Fin.last _)
    simp at this
    simp [ix, this]) (Fin.ext α.2.1.symm))⟩⟩
theorem tensor_power_action_apply [DecidableEq C] (t : Mx g S) (u : S) (v : TensorCoordinates₂ g δ S) (x : C) : (tens (C := C) (J := J) t u).a * ∑ α, single ((Uz δ).at J α) x (tn v α) =
    ∑ α, single ((Uz δ).at J α) x (tn (u ^ δ • slotwiseTensorAction (fun _ => t) v) α) := by
  refine (Matrix.mul_sum _ _ _).trans ?_
  ext r y
  rw [Matrix.sum_apply, Matrix.sum_apply]
  by_cases e : y = x
  swap
  · simp [mul_single_apply_of_ne _ _ _ _ _ e, Ne.symm e]
  subst e
  simp only [mul_single_apply_same]
  by_cases h : ∃ α, (Uz δ).at J α = r
  · obtain ⟨α, rfl⟩ := h
    obtain ⟨s, rfl⟩ := tensorIndex_bijective.2 α
    rw [Finset.sum_eq_single (ix s) (f := fun α => single _ _ _ _ _) (fun β _ n => single_apply_of_row_ne (fun e => n (Subtype.ext (congrArg Prod.fst e))) _ _ _) (by simp),
      single_apply_same, ← tensorIndex_bijective.sum_comp]
    simp only [tensor_apply_index, Pi.smul_apply, slotwiseTensorAction, smul_eq_mul, Finset.mul_sum, ← mul_assoc]
    refine Finset.sum_congr rfl fun b _ => congrArg (· * _) ((if_pos ⟨rfl, rfl⟩).trans ?_)
    rw [Fin.prod_univ_castSucc]; simp [ix, Lt.at]
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero fun α _ => single_apply_of_row_ne (fun e => h ⟨α, e⟩) _ _ _]
    refine fun α _ => mul_eq_zero_of_left (by_contra fun k => h ?_) _
    have q : r.2 = ((Uz δ).at J α).2 ∧ r.1.2 = α.1.2 := by_contra fun n => k (if_neg n)
    have w := right_ne_zero_of_mul fun e => k ((if_pos q).trans e)
    refine ⟨⟨r.1, q.2 ▸ α.2.1, fun s => Iff.trans ?_ (α.2.2 s)⟩, Prod.ext rfl q.1.symm⟩
    have := fun e => w (Finset.prod_eq_zero (Finset.mem_univ s) e)
    simp only [Lt.at] at this
    cases e : r.1.1 s <;> cases e' : α.1.1 s <;> simp_all
def sp (δ : ℕ) : Mx g S →* Module.End S (TensorCoordinates₂ g δ S) where
  toFun t := { toFun := slotwiseTensorAction fun _ => t
               map_add' x y := by funext s; simp [slotwiseTensorAction, mul_add, Finset.sum_add_distrib]
               map_smul' r x := by funext s; simp [slotwiseTensorAction, Finset.mul_sum, mul_left_comm] }
  map_one' := LinearMap.ext fun v => funext fun s => by
    show ∑ b, _ = v s
    rw [Finset.sum_eq_single s (fun b _ h => ?_) (by simp)]
    · simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) (by exact one_apply_ne hi.symm)) _
  map_mul' A B := LinearMap.ext fun v => funext fun s => by
    show ∑ b, _ = ∑ b, _ * ∑ b', _
    simp only [mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.sum_mul, Finset.mul_sum, Finset.prod_mul_distrib, mul_assoc]
    exact Finset.sum_comm
theorem map_tensorPowerAction {S' : Type} [CommRing S'] (f : S →+* S') (t : Mx g S) (v : TensorCoordinates₂ g δ S) (s) : f (sp δ t v s) = sp δ (t.map f) (fun s => f (v s)) s := by
  simp [sp, slotwiseTensorAction]

end TranscendenceDegreeOne.E.FG
