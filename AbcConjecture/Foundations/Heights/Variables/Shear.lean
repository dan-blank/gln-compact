module

public import AbcConjecture.Foundations.Heights.Variables.MostPrimes
public import AbcConjecture.Foundations.Heights.ShearDivision.Residues

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights

namespace Regime
open ShearDivision
variable {R : Regime} {σ τ : Type} [Fintype σ] [Fintype τ]
theorem hasSize_nearlyIndependent_add_small {Z : IntVariableSeq} {z} {V : τ → IntVariableSeq} (h : R.HasSize Z z) (l : ∀ β i, Loc (V β i)) (hi : R.NearlyIndependent Z V)
    (f : ℕ → (τ → ℤ) → ℤ)
    (hb : ∃ C : ℝ, R.Below (fun i ω => f i fun β => V β i ω) fun i => C * Real.exp (z i) / R.J i) :
    R.HasSize (fun i ω => Z i ω + f i fun β => V β i ω) z ∧ R.NearlyIndependent (fun i ω => Z i ω + f i fun β => V β i ω) V := by
  obtain ⟨C, hb⟩ := hb
  obtain ⟨lZ, hz, -⟩ := hasSize_iff.1 h
  have lV := fun i => JetTheory.Loc.pi fun β => l β i
  refine Joint.hasSize_nInd ?_ (fun i => ((lZ i).pair (lV i)).comp fun c => c.1 + f i c.2) l hz
  refine isBigO_of_nonneg_of_le (IsBigO.add (joint_of h hi) (IsBigO.add (negligible_const_div (2 * |C|)) hb)) (fun _ => totalVariation_nonneg _ _) ?_
  filter_upwards [eventually_J_pos] with i hJ
  refine (totalVariation_joint_shear_le (lZ i) (lV i) (z i) (f i) (C * Real.exp (z i) / R.J i)).trans (le_of_eq ?_)
  rw [abs_div, abs_mul, abs_of_pos hJ, abs_of_pos (Real.exp_pos _)]
  congr 2
  field_simp
theorem config_update_add_small [DecidableEq σ] {Z : σ → IntVariableSeq} {z : σ → ℕ → ℝ} (h : R.Config Z z) (α : σ)
    (f : ℕ → (σ → ℤ) → ℤ) (hf : ∀ i, DependsOn (f i) {α}ᶜ)
    (hb : ∃ C : ℝ, R.Below (fun i ω => f i fun β => Z β i ω) fun i => C * Real.exp (z α i) / R.J i) :
    R.Config (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) z ∧
      R.SameLaw Z (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) := by
  let e : {β // β ≠ α} ↪ σ := Function.Embedding.subtype _
  let g : ℕ → ({β // β ≠ α} → ℤ) → ℤ := fun i v => f i fun β => if hβ : β = α then 0 else v ⟨β, hβ⟩
  have hg : ∀ i ω, (g i fun β => (Z ∘ e) β i ω) = f i fun β => Z β i ω := fun i ω =>
    hf i fun β hβ => dite_eq_right hβ
  have h₁ := hasSize_nearlyIndependent_add_small (h.hasSize α) (V := Z ∘ e) (fun β i => h.1 _ i) (h.nInd α e fun β => β.2) g
    (by simpa only [hg] using hb)
  simp only [hg] at h₁
  have h₂ := ((h.comp e).option h₁.1 h₁.2).comp (Equiv.optionSubtypeNe α).symm.toEmbedding
  have h₃ : R.Config (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) z := by
    convert h₂ using 1 <;> funext β <;> by_cases hβ : β = α
    · simp [hβ]
    · simp [hβ, e]
    · simp [hβ]
    · simp [hβ, e]
  exact ⟨h₃, h.sameLaw h₃⟩
section Hats
variable [DecidableEq σ] [DecidableEq τ]
theorem exists_hat {Z : σ → IntVariableSeq} (l : ∀ α i, Loc (Z α i)) (h : R.IndepRes Z) : ∃ E, R.Hat Z E := by
  choose E hE hE' using fun p : ℕ × Nat.Primes =>
    exists_hat_index (q := (p.2 : ℕ) ^ R.n) (Z := fun α => Z α p.1) fun α => l α p.1
  exact ⟨E, Eventually.of_forall hE,
    isBigO_of_nonneg_of_le (indepRes_iff.1 h) (fun _ => residue_prob_nonneg _) (Eventually.of_forall hE')⟩
theorem Hat.indepRes {Z : σ → IntVariableSeq} {E} (h : R.Hat Z E) (l : ∀ α i, Loc (Z α i)) : R.IndepRes Z :=
  indepRes_iff.2 (isBigO_of_nonneg_of_le h.2 (fun _ => totalVariation_nonneg _ _) (h.1.mono fun p hp => totalVariation_residues_le_prob_ne (fun α => l α p.1) hp))
theorem Hat.comp {Z : σ → IntVariableSeq} {E} (h : R.Hat Z E) (e : τ ↪ σ) : R.Hat (Z ∘ e) fun p => E p ∘ e :=
  hat_map h (fun _ => AddMonoidHom.pi fun β => Pi.evalAddMonoidHom _ (e β))
    (Eventually.of_forall fun _ => e.injective.surjective_comp_right) fun _ _ => rfl
theorem Hat.smul {Z : σ → IntVariableSeq} {E} (h : R.Hat Z E) (l : ∀ α i, Loc (Z α i)) (g : GroupSeq) :
    R.Hat (fun α => g • Z α) fun p α => variableMap₂ (g p.1) (E p α) := by
  refine ⟨h.1.mono fun p hp => hp.variableMap₃ (g p.1), isBigO_of_nonneg_of_le h.2 (fun _ => residue_prob_nonneg _) (h.1.mono fun p hp => ?_)⟩
  exact (JetTheory.prob_renameVar (g p.1) ((hp.1.pair (JetTheory.Loc.pi fun α => l α p.1)).comp
    fun c => ∃ α, c.1 α ≠ (c.2 α : ZMod _))).le
theorem Hat.aeq {Z Z' : σ → IntVariableSeq} {E} (h : R.Hat Z E) (e : ∀ α, R.AlmostEqual (Z α) (Z' α)) : R.Hat Z' E := by
  refine ⟨h.1, isBigO_of_nonneg_of_le (h.2.add (IsBigO.sum (s := Finset.univ) fun α _ => IsBigO.comp_tendsto (e α) R.tendsto_fst_mostPrimes))
    (fun _ => residue_prob_nonneg _) (Eventually.of_forall fun p => ?_)⟩
  have hsub : {ω | ∃ α, E p α ω ≠ (Z' α p.1 ω : ZMod _)} ⊆
      {ω | ∃ α, E p α ω ≠ (Z α p.1 ω : ZMod _)} ∪ ⋃ α, {ω | Z α p.1 ω ≠ Z' α p.1 ω} := by
    rintro ω ⟨α, hα⟩
    by_cases hZ : Z α p.1 ω = Z' α p.1 ω
    · exact Or.inl ⟨α, by rwa [hZ]⟩
    · exact Or.inr (Set.mem_iUnion.2 ⟨α, hZ⟩)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_))
  exact (measureReal_iUnion_fintype_le _).trans_eq (by rw [Finset.sum_apply]; rfl)
theorem Hat.shear {Z : σ → IntVariableSeq} {E} (h : R.Hat Z E) {α γ : σ} (hne : α ≠ γ) {β χ : IntegerSeq} (hβ : R.Exp β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) : R.Hat (Function.update Z α (β • Z α + χ • Z γ)) fun p =>
      Function.update (E p) α fun ω => (β p.1 : ZMod _) * E p α ω + (χ p.1 : ZMod _) * E p γ ω := by
  have := hat_map h (Z' := Function.update Z α (β • Z α + χ • Z γ))
    (fun p => shearHom α γ (β p.1 : ZMod _) (χ p.1 : ZMod _))
    ((mostPrimes_isUnit hβ h0).mono fun p hp => shearHom_surjective hne hp _) fun p ω => by
      funext δ
      by_cases hδ : δ = α <;> simp [shearHom, hδ]
  convert this using 1
  funext p δ ω
  by_cases hδ : δ = α
  · subst hδ
    simp [shearHom]
  · simp [shearHom, hδ]
end Hats

theorem Config.indepRes' {Z : σ → IntVariableSeq} {z : σ → ℕ → ℝ} (h : R.Config Z z) : R.IndepRes Z := by
  have hn := (h.2.2.add (negligible_const_div (Fintype.card σ * 2))).comp_tendsto R.tendsto_fst_mostPrimes
  refine indepRes_iff.2 (isBigO_of_nonneg_of_le hn (fun _ => totalVariation_nonneg _ _) ?_)
  filter_upwards [mostPrimes_mul_pow_le_exp, R.tendsto_fst_mostPrimes.eventually (eventually_all.2 fun α => (h.2.1 α).1),
    R.tendsto_fst_mostPrimes.eventually eventually_J_pos] with p hp hz hJ
  have h1 : 1 ≤ (p.2 : ℕ) ^ R.n := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  refine (totalVariation_residues_le_add (fun α => h.1 α p.1) _ (fun _ => by exact_mod_cast h1) _).trans
    (add_le_add le_rfl ((totalVariation_pi_emod_le_sum _ _ fun _ => h1).trans ?_))
  rw [mul_div_assoc, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun α _ => (totalVariation_boxLaw_emod_le _ h1).trans ?_
  rw [div_le_div_iff₀ (Real.exp_pos _) hJ]
  linarith [Real.exp_le_exp.2 (hz α)]
theorem IndepRes.comp {Z : σ → IntVariableSeq} (h : R.IndepRes Z) (l : ∀ α i, Loc (Z α i)) (e : τ ↪ σ) :
    R.IndepRes (Z ∘ e) := by
  classical
  obtain ⟨E, hE⟩ := exists_hat l h
  exact (hE.comp e).indepRes fun β => l (e β)
theorem IndepRes.of_sameLaw {Z Z' : σ → IntVariableSeq} (h : R.IndepRes Z) (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i))
    (hl : R.SameLaw Z Z') : R.IndepRes Z' := by
  refine indepRes_iff.2 (isBigO_of_nonneg_of_le ((IsBigO.comp_tendsto hl.symm R.tendsto_fst_mostPrimes).add (indepRes_iff.1 h))
    (fun _ => totalVariation_nonneg _ _) (Eventually.of_forall fun p => ?_))
  have h1 : 1 ≤ (p.2 : ℕ) ^ R.n := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have := totalVariation_residues_le_add (fun α => l' α p.1) (fun _ => (((p.2 : ℕ) ^ R.n : ℕ) : ℤ)) (fun _ => by exact_mod_cast h1)
    (UniformNameMeasure.map fun ω α => Z α p.1 ω)
  rwa [map_comp (JetTheory.Loc.pi fun α => l α p.1)] at this
theorem IndepRes.shear [DecidableEq σ] {Z : σ → IntVariableSeq} (h : R.IndepRes Z) (l : ∀ α i, Loc (Z α i)) {α γ : σ}
    (hne : α ≠ γ) {β χ : IntegerSeq} (hβ : R.Exp β) (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) :
    R.IndepRes (Function.update Z α (β • Z α + χ • Z γ)) := by
  obtain ⟨E, hE⟩ := exists_hat l h
  refine (hE.shear hne hβ h0).indepRes fun δ i => ?_
  by_cases hδ : δ = α
  · rw [hδ, Function.update_self]
    exact ((l α i).pair (l γ i)).comp fun c => β i * c.1 + χ i * c.2
  · rw [Function.update_of_ne hδ]
    exact l δ i
end Regime

end AbcFoundations.Heights
