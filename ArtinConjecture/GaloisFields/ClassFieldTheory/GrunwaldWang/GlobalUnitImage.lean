import ArtinConjecture.GaloisFields.ClassFieldTheory.GrunwaldWang.LocalPowers
set_option autoImplicit false
noncomputable section
open scoped NumberField Topology Classical

namespace ArtinGaloisProofs.GrunwaldWangClassField
open IsDedekindDomain WeilDeligneTheory

section ClassGroup
variable {k : Type} [Field k] [NumberField k] {S : Set (HeightOneSpectrum (𝓞 k))}
  {l : HeightOneSpectrum (𝓞 k)} {m : ℕ}

abbrev gl (v : HeightOneSpectrum (𝓞 k)) : kˣ →* (v.adicCompletion k)ˣ :=
  Units.map (algebraMap k (v.adicCompletion k)).toMonoidHom

theorem v_gl (v : HeightOneSpectrum (𝓞 k)) (y : kˣ) :
    Valued.v ((gl v y : (v.adicCompletion k)ˣ) : v.adicCompletion k) = v.valuation k y :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (y : k)

theorem ideleEval_principal_eq_local (v : HeightOneSpectrum (𝓞 k)) (y : kˣ) : evI v (principalIdele₄ k y) = gl v y := ideleComponent_principalIdele₂ v y

def IsGenAt (S : Set (HeightOneSpectrum (𝓞 k))) (q : HeightOneSpectrum (𝓞 k)) (y : kˣ) : Prop :=
  q.valuation k y = WithZero.exp (-1) ∧ ∀ v, v ∉ S → v ≠ q → v.valuation k y = 1

theorem finite_nonunit (a : IdeleGroup₄ k) :
    {v : HeightOneSpectrum (𝓞 k) | Valued.v (evI v a : v.adicCompletion k) ≠ 1}.Finite := by
  have h1 := a.2.val.2
  have h2 := (a.2⁻¹).val.2
  refine Filter.eventually_cofinite.1 ((h1.and h2).mono fun v hv => ?_)
  have e1 : Valued.v (evI v a : v.adicCompletion k) ≤ 1 := hv.1
  have e2 : Valued.v (evI v a⁻¹ : v.adicCompletion k) ≤ 1 := hv.2
  rw [map_inv, Units.val_inv_eq_inv_val, map_inv₀] at e2
  exact le_antisymm e1 ((inv_le_one₀ ((Valuation.pos_iff _).2 (evI v a).ne_zero)).1 e2)

theorem ord_local_eq_one_of_isGenAt {q : HeightOneSpectrum (𝓞 k)} {y : kˣ} (hy : IsGenAt S q y) : F.od (gl q y) = 1 :=
  F.completion_ord_eq_iff.2 (by rw [v_gl, hy.1])

theorem exists_principal_mul_mem_sUnitIdeles_of_isGenAt (hgen : ∀ q, q ∉ S → ∃ y, IsGenAt S q y) (a : IdeleGroup₄ k) :
    ∃ c : kˣ, principalIdele₄ k c * a ∈ IdelesUnitOutside₂ S := by
  have key : ∀ (T : Finset (HeightOneSpectrum (𝓞 k))) (a : IdeleGroup₄ k),
      (∀ v, v ∉ S → v ∉ T → Valued.v (evI v a : v.adicCompletion k) = 1) → ∃ c : kˣ, principalIdele₄ k c * a ∈ IdelesUnitOutside₂ S := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro a ha
      exact ⟨1, by rw [map_one, one_mul]; exact mem_idelesUnitOutside₂.2 fun v hv => ha v hv (Finset.notMem_empty v)⟩
    | insert q T hqT ih =>
      intro a ha
      by_cases hq : q ∈ S
      · exact ih a fun v hv hvT => ha v hv (by
          rw [Finset.mem_insert, not_or]; exact ⟨fun e => hv (e ▸ hq), hvT⟩)
      · obtain ⟨y, hy⟩ := hgen q hq
        obtain ⟨c, hc⟩ := ih (principalIdele₄ k (y ^ (-F.od (evI q a))) * a) fun v hv hvT => by
          rw [map_mul, ideleEval_principal_eq_local, map_zpow]
          by_cases e : v = q
          · subst e
            refine F.mem_completionUnits_iff_valued.1 ?_
            rw [F.mem_completionUnits_iff_ord, F.completion_ord_mul, F.completion_ord_zpow, ord_local_eq_one_of_isGenAt hy]; ring
          · rw [Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, v_gl, hy.2 v hv e, one_zpow,
              one_mul]
            exact ha v hv (by rw [Finset.mem_insert, not_or]; exact ⟨e, hvT⟩)
        exact ⟨c * y ^ (-F.od (evI q a)), by rw [map_mul, mul_assoc]; exact hc⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset (HeightOneSpectrum (𝓞 k)),
      ∀ v, Valued.v (evI v a : v.adicCompletion k) ≠ 1 → v ∈ T :=
    ⟨(finite_nonunit a).toFinset, fun v hv => (finite_nonunit a).mem_toFinset.2 hv⟩
  exact key T a fun v _ hvT => by_contra fun h => hvT (hT v h)

end ClassGroup
end ArtinGaloisProofs.GrunwaldWangClassField
