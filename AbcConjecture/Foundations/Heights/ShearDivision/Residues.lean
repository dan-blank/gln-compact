module

public import AbcConjecture.Foundations.Heights.ShearDivision.JointLaw
public import AbcConjecture.Foundations.Heights.Variables.MostPrimes

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights.ShearDivision
open Regime

section Index
variable {σ : Type} [Fintype σ]

theorem residue_prob_mono {A B : NameSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : pr A ≤ pr B := measureReal_mono fun ω => h ω

theorem totalVariation_residues_le_add {Z : σ → NameSampleSpace → ℤ} (l : ∀ α, Loc (Z α)) (Q : σ → ℤ) (hQ : ∀ α, 1 ≤ Q α) (p : Measure (σ → ℤ))
    [IsProbabilityMeasure p] :
    tv (UniformNameMeasure.map fun ω α => Z α ω % Q α) (Measure.pi fun α => resLaw (Q α)) ≤
      tv (UniformNameMeasure.map fun ω α => Z α ω) p + tv (p.map fun x α => x α % Q α) (Measure.pi fun α => resLaw (Q α)) := by
  have := fun α => resLaw_prob (hQ α)
  exact (totalVariation_triangle _ _ _).trans (add_le_add (totalVariation_comp_le (JetTheory.Loc.pi l) (fun x α => x α % Q α) p) le_rfl)

variable [DecidableEq σ] {q : ℕ} [NeZero q]

theorem unif_map_val {E : NameSampleSpace → σ → ZMod q} (h : Unif E) :
    UniformNameMeasure.map (fun ω α => ((E ω α).val : ℤ)) = Measure.pi fun _ => resLaw q := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have := resLaw_prob (u := q) (by exact_mod_cast hq)
  have l : Loc fun ω α => ((E ω α).val : ℤ) := h.1.comp fun x α => ((x α).val : ℤ)
  refine Measure.ext_of_singleton fun c => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), Measure.pi_singleton,
    ENNReal.toReal_prod, ← measureReal_def, map_measureReal_apply (loc_measurable l) MeasurableSet.of_discrete]
  have hc : (Set.Ico (0 : ℤ) q).ncard = q := by rw [← Finset.coe_Ico, Set.ncard_coe_finset]; simp
  simp only [← measureReal_def, uniformOn_real_singleton (Set.finite_Ico _ _), hc]
  by_cases hin : ∀ α, c α ∈ Set.Ico (0 : ℤ) q
  · have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = {ω | E ω = fun α => (c α : ZMod q)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
      refine forall_congr' fun α => ⟨fun h' => by rw [← h', Int.cast_natCast, ZMod.natCast_zmod_val], fun h' => ?_⟩
      rw [h', ZMod.val_intCast, Int.emod_eq_of_lt (hin α).1 (hin α).2]
    rw [e]
    refine (h.2 _).trans ?_
    simp [hin]
  · obtain ⟨α, hα⟩ := not_forall.1 hin
    have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => hα ?_
      rw [← Set.mem_singleton_iff.1 hω]
      exact ⟨Nat.cast_nonneg _, Int.ofNat_lt.2 (ZMod.val_lt _)⟩
    rw [e, measureReal_empty, Finset.prod_eq_zero (Finset.mem_univ α) (by simp [hα])]

theorem exists_hat_index {Z : σ → NameSampleSpace → ℤ} (l : ∀ α, Loc (Z α)) : ∃ E : σ → NameSampleSpace → ZMod q,
    (Unif fun ω α => E α ω) ∧ (pr fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤
      tv (UniformNameMeasure.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => resLaw q) := by
  obtain ⟨E₀, -, -, hE₀, -⟩ := JetTheory.exists_fresh (σ → ZMod q) ∅
  have lZ : Loc fun ω α => (Z α ω : ZMod q) := (JetTheory.Loc.pi l).comp fun x α => (x α : ZMod q)
  have lr : Loc fun ω α => Z α ω % (q : ℤ) := (JetTheory.Loc.pi l).comp fun x α => x α % (q : ℤ)
  have lv : Loc fun ω α => ((E₀ ω α).val : ℤ) := hE₀.1.comp fun x α => ((x α).val : ℤ)
  obtain ⟨I, hI⟩ := hE₀.1
  obtain ⟨I', hI'⟩ := lZ
  obtain ⟨g, -, hg⟩ := JetTheory.conj_near (I := I ∪ I') (hI.mono (by simp)) (hI'.mono (by simp))
    (ε := tv (UniformNameMeasure.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => resLaw q)) fun A => by
      rw [← unif_map_val hE₀, totalVariation_comm]
      have h := (abs_sub_le_iff.1 (abs_sub_le_totalVariation (UniformNameMeasure.map fun ω α => ((E₀ ω α).val : ℤ))
        (UniformNameMeasure.map fun ω α => Z α ω % (q : ℤ)) {c | (fun α => (c α : ZMod q)) ∈ A})).1
      rw [map_measureReal_apply (loc_measurable lv) MeasurableSet.of_discrete,
        map_measureReal_apply (loc_measurable lr) MeasurableSet.of_discrete] at h
      simpa [pr] using h
  exact ⟨fun α ω => variableMap₂ g E₀ ω α, hE₀.variableMap₃ g, (residue_prob_mono fun ω hω => Function.ne_iff.2 hω).trans hg⟩
end Index

section Hom
variable {σ τ K : Type} [CommRing K]

def shearHom [DecidableEq σ] (α γ : σ) (b c : K) : (σ → K) →+ (σ → K) :=
  AddMonoidHom.mk' (fun x => Function.update x α (b * x α + c * x γ)) fun x y => by
    funext δ
    by_cases hδ : δ = α <;> simp [hδ]
    ring

theorem shearHom_surjective [DecidableEq σ] {α γ : σ} (hne : α ≠ γ) {b : K} (hb : IsUnit b) (c : K) :
    Function.Surjective (shearHom α γ b c) := fun y => by
  obtain ⟨b', hb'⟩ := hb.exists_right_inv
  refine ⟨Function.update y α (b' * (y α - c * y γ)), funext fun δ => ?_⟩
  by_cases hδ : δ = α
  · simp [shearHom, hδ, hne.symm, ← mul_assoc, hb']
  · simp [shearHom, hδ]

end Hom

variable {R : Regime} {σ τ : Type} [Fintype σ] [Fintype τ]

end AbcFoundations.Heights.ShearDivision
