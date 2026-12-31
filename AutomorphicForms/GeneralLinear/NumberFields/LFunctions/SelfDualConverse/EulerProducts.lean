import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SelfDualConverse.Steps

open NumberField Filter Topology RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.QuarticTwistFamilies.EulerProductEquations
open GeneralLinearForms.RamanujanBridge GeneralLinearForms.AdelicTransferComparison

variable {C E P : Type} [CommRing C] [TopologicalSpace C] [Fn C] [Field E] [NumberField E] {Ψ : C ≃+* ℂ} {π : P ≃ Pl E} {V : P → Prop} {W : Finset (Pl E)}
  {F F' : P → C → C} {A A' : Regular.Lists E}

omit [Fn C] in
theorem hasProd_iff (k : Iso Ψ) (hV : ∀ v, V v ↔ π v ∈ W) {G : P → C} {G' : Pl E → ℂ} (h : ∀ v, Ψ (G v) = G' (π v)) (x : C) :
    (∀ U ∈ 𝓝 x, ∃ (l : ℕ) (u : Fin l → P), ∀ (r : ℕ) (w : Fin r → P), Inj w → (∀ i, ¬ V (w i)) → (∀ j, V (u j) ∨ ∃ i, w i = u j) → (prod fun i => G (w i)) ∈ U) ↔
      HasProd (fun v : {v // v ∉ W} => G' v.1) (Ψ x) := by
  have hp {r : ℕ} (w : Fin r → P) : Ψ (prod fun i => G (w i)) = ∏ i, G' (π (w i)) := by simp only [AdelicTransferComparison.prod_eq, map_prod, h]
  show _ ↔ Tendsto (fun b : Finset {v // v ∉ W} => ∏ v ∈ b, G' v.1) atTop _
  rw [tendsto_atTop']
  constructor
  · intro H U hU
    obtain ⟨l, u, hu⟩ := H _ (k.1.continuousAt hU)
    refine ⟨(Finset.univ.image fun j => π (u j)).subtype _, fun b hb => ?_⟩
    have := hu _ (fun i => π.symm (b.equivFin.symm i).1.1)
      (fun i j e => b.equivFin.symm.injective (Subtype.ext (Subtype.ext (π.symm.injective e))))
      (fun i e => (b.equivFin.symm i).1.2 (by simpa using (hV _).1 e))
      (fun j => or_iff_not_imp_left.2 fun n => ⟨b.equivFin ⟨⟨π (u j), mt (hV _).2 n⟩, hb (by simp)⟩, by simp⟩)
    rw [Set.mem_preimage, hp] at this
    simp only [Equiv.apply_symm_apply] at this
    rwa [b.equivFin.symm.prod_comp fun v => G' v.1.1, Finset.prod_coe_sort b fun v => G' v.1] at this
  · intro H U hU
    obtain ⟨a, ha⟩ := H _ (k.2.continuousAt (x := Ψ x) (by rwa [Ψ.symm_apply_apply]))
    refine ⟨_, fun i => π.symm (a.equivFin.symm i).1.1, fun r w wi wV wu => ?_⟩
    have := ha (Finset.univ.map ⟨fun i => ⟨π (w i), mt (hV _).2 (wV i)⟩, fun i j e => wi i j (π.injective (congrArg Subtype.val e))⟩) fun v hv => by
      obtain e | ⟨i, e⟩ := wu (a.equivFin ⟨v, hv⟩)
      · exact (v.2 (by simpa using (hV _).1 e)).elim
      · exact Finset.mem_map.2 ⟨i, Finset.mem_univ _, Subtype.ext ((congrArg π e).trans (by simp))⟩
    rw [Finset.prod_map] at this
    have e : Ψ.symm (Ψ (prod fun i => G (w i))) ∈ U := by rw [hp]; exact this
    rwa [Ψ.symm_apply_apply] at e

theorem all {p : C → Prop} {p' : ℂ → Prop} (h : ∀ x, p x ↔ p' (Ψ x)) : (∀ x, p x) ↔ ∀ z, p' z := (forall_congr' h).trans Ψ.surjective.forall.symm
theorem map_nat (n : ℕ) : Ψ (nat n) = (n : ℝ) := by rw [nat_eq, map_natCast]; rfl
theorem map_one_sub (s : C) : Ψ (1 + -s) = 1 - Ψ s := by rw [map_add, map_one, map_neg, sub_eq_add_neg]

end EulerProductEquations
end GeneralLinearForms.QuarticTwistFamilies
