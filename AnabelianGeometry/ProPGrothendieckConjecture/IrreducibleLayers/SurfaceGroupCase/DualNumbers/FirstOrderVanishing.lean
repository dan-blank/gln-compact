import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.DualNumbers.CocycleObstruction
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.CocyclesWithGivenValues

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions DualNumber TrivSqZeroExt
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V]
def isContinuousAdditiveMap (m : V → ℂ_[p]) : Prop := Continuous m ∧ ∀ u v, m (u * v) = m u + m v
def isContinuousRightCocycle (ψ : V →* ℂ_[p]) (a : V → ℂ_[p]) : Prop := Continuous a ∧ ∀ u v, a (u * v) = a v + a u * ψ v
def cupProductCochain : (V → ℂ_[p]) →ₗ[ℂ_[p]] (V → ℂ_[p]) →ₗ[ℂ_[p]] V → V → ℂ_[p] := .mk₂ _ (fun a c u v => a u * c v) (fun _ _ _ => by ext; simp [add_mul]) (fun _ _ _ => by ext; simp [mul_assoc])
  (fun _ _ _ => by ext; simp [mul_add]) fun _ _ _ => by ext; simp [mul_left_comm]
variable [IsTopologicalGroup V] [CompactSpace V] [TotallyDisconnectedSpace V] {g : ℕ} {x : Fin g ⊕ Fin g → V}
theorem twoCocycle_split_of_obstruction_eq_zero (hP : ProP p V) (sf : IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr)) {ψ : V →* ℂ_[p]} (cψ : Continuous ψ) (fx : ∀ w, mu (fun i => ψ (x i) - 1) w = 0 → ∃ c ∈ ContinuousTwistedCocycles ψ, c ∘ x = w) :
    ∃ ob : (V → V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], (∀ l e, isContinuousAdditiveMap l → ob (cupProductCochain l e) = mu (l ∘ x) (e ∘ x)) ∧ (∀ a, isContinuousRightCocycle ψ a → (∀ c ∈ ContinuousTwistedCocycles ψ, ob (cupProductCochain a c) = 0) → ∃ s, ∀ y, a y = s * (ψ y - 1)) ∧
    (∀ (z : V → V → ℂ_[p]) (e : V → ℂ_[p]), (∀ a b, e (a * b) = e a + e b + z a b) → ob z = 0) ∧
    ∀ z : V → V → ℂ_[p], (Continuous fun w : V × V => z w.1 w.2) → isNormalizedTwoCocycle z → ob z = 0 → ∃ e : V → ℂ_[p], Continuous e ∧ ∀ a b, e (a * b) = e a + e b + z a b := by
  obtain ⟨u, v, h1, h2, h3, h4⟩ := exists_obstruction_two_cocycle_coboundary hP sf
  let ob : (V → V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] := ⟨⟨fun z => ∑ k, (z (u k) (x k) - z (v k) (x k)), fun _ _ => by simp [Finset.sum_add_distrib]; ring⟩, fun _ _ => by simp [mul_sub, mul_add, Finset.mul_sum]⟩
  have o : ∀ z, ob z = ∑ k, (z (u k) (x k) - z (v k) (x k)) := fun z => rfl
  refine ⟨ob, fun l e a => ?_, fun a ha h => ?_, by simpa only [o] using h3, by simpa only [o] using h4⟩
  · have : ∀ i, l (u (.inl i)) = 0 ∧ l (v (.inl i)) = l (x (.inr i)) ∧ l (u (.inr i)) = l (x (.inl i)) ∧ l (v (.inr i)) = 0 :=
      h2 (Multiplicative ℂ_[p]) (.mk' (fun y => .ofAdd (l y)) a.2)
    rw [o, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp [cupProductCochain, this i]; ring
  let L : (V → ℂ_[p]) → (Fin g ⊕ Fin g → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] := fun a => ∑ k, (a (u k) - a (v k)) • .proj k
  have e : ∀ a w, L a w = ∑ k, (a (u k) - a (v k)) * w k := fun a w => by simp [L]
  have := mem_span_of_iInf_ker_le_ker (L := fun _ : Unit => L ψ) (K := L a) fun w m => by
    have : ∀ i, ψ (u (.inl i)) = 1 ∧ ψ (v (.inl i)) = ψ (x (.inr i)) ∧ ψ (u (.inr i)) = ψ (x (.inl i)) ∧ ψ (v (.inr i)) = 1 := by
      simpa [Units.ext_iff] using h2 _ ψ.toHomUnits
    obtain ⟨c, m', rfl⟩ := fx w (.trans (by
      rw [e, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp [this i]; ring) ((Submodule.mem_iInf _).1 m ()))
    exact .trans (by simp [e, o, cupProductCochain, sub_mul]) (h c m')
  rw [Set.range_const, Submodule.mem_span_singleton] at this
  obtain ⟨s, hs⟩ := this
  have n : ∀ y, ψ y ≠ 0 := fun y => (ψ.toHomUnits y).ne_zero
  have a1 : a 1 = 0 := by simpa using ha.2 1 1
  refine ⟨s, h1 ⟨⟨⟨{y | a y = s * (ψ y - 1)}, fun {y z} (b : _ = _) (c : _ = _) => show _ = _ by rw [ha.2, b, c, map_mul]; ring⟩, by simp [a1]⟩, fun {y} (b : _ = _) => ?_⟩
    (isClosed_eq ha.1 (by fun_prop)) fun k => ?_⟩
  · have := ha.2 y y⁻¹
    have t := map_mul ψ y y⁻¹
    rw [mul_inv_cancel, map_one] at t
    rw [mul_inv_cancel, a1, b] at this
    show _ = _
    linear_combination s * t - this
  · classical
    have b := LinearMap.congr_fun hs (Pi.single k 1)
    simp only [LinearMap.smul_apply, e, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, smul_eq_mul] at b
    have := ha.2 (u k * (v k)⁻¹) (v k)
    have t := map_mul ψ (u k * (v k)⁻¹) (v k)
    rw [inv_mul_cancel_right] at t this
    exact mul_right_cancel₀ (n (v k)) (by linear_combination s * t - this - b)
end ProPGrothendieck.IR
