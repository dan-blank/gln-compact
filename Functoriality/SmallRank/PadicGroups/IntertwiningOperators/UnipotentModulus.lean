import Functoriality.SmallRank.PadicGroups.IntertwiningOperators.HeightFunctions
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.G4
open AdelicSymplecticBasics G1
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
variable {𝔣 : Fam n v} {l l' : 𝔣.Ch}
theorem S_closed : IsClosed (𝔣.S l l' : Set (Sp n (Fv F v))) := (uSp_closed _).inter (uSp_closed _)
instance S_lc : LocallyCompactSpace (𝔣.S l l') := locallyCompactSpace_closed_subgroup S_closed
variable (𝔣 l l') in
abbrev μS : Measure (𝔣.S l l') := normalizedHaar _ {u | u.1 ∈ Kv n v}
instance μS_haar : (μS 𝔣 l l').IsHaarMeasure :=
  (normalizedHaar_spec_of_isCompact_isOpen (H := 𝔣.S l l') (S_closed.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_integralSp)
    (isOpen_Kv.preimage continuous_subtype_val) ⟨1, one_mem (Kv n v)⟩).1
theorem cpt_conj {lam : Fin n → ℤ} {C : Set (Sp n (Fv F v))} (hC : IsCompact C) (h : C ⊆ localUnipotentRadicalSp v lam) :
    ∃ k : ℤ, ∀ g ∈ C, tt v (k • lam) * g * (tt v (k • lam))⁻¹ ∈ Kv n v := by
  obtain ⟨B, hB⟩ := (hC.image (f := fun g : Sp n (Fv F v) => matrixEntrySupNorm g.val)
    (mnorm_cont.comp continuous_subtype_val)).bddAbove
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt B (one_lt_residueCard₇ v)
  refine ⟨m, fun g hg => mem_integralSp_iff.2 fun a b => ?_⟩
  rw [tt_conj, norm_mul, norm_unif_zpow, doubledWeight_smul, doubledWeight_smul]
  rcases le_or_gt (wtL lam a) (wtL lam b) with e | e
  · rw [mem_uSp.1 (h hg) a b e]
    by_cases d : a = b
    · subst d; rw [one_apply_eq, norm_one]; simp
    · simp [one_apply_ne d]
  · have h1 : ‖g.val a b‖ ≤ qv v ^ (m : ℤ) := by
      simpa using (le_mnorm g.val a b).trans ((hB ⟨g, hg, rfl⟩).trans hm.le)
    refine (mul_le_mul_of_nonneg_left h1 (zpow_pos (residueCard_pos₃ v) _).le).trans ?_
    rw [← zpow_add₀ (residueCard_ne_zero₄ v)]
    exact zpow_le_one_of_nonpos₀ (one_lt_residueCard₇ v).le (by nlinarith)
def cA {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (V : Subgroup G) (t : G)
    (h : ∀ x ∈ V, t⁻¹ * x * t ∈ V) (h' : ∀ x ∈ V, t * x * t⁻¹ ∈ V) : V ≃ₜ* V where
  toFun x := ⟨_, h x.1 x.2⟩
  invFun x := ⟨_, h' x.1 x.2⟩
  left_inv x := Subtype.ext (by simp [mul_assoc])
  right_inv x := Subtype.ext (by simp [mul_assoc])
  map_mul' x y := Subtype.ext (by simp [mul_assoc])
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
theorem doubledWeight_eq_of_regular_eq (hl : 𝔣.Reg l) (l' : 𝔣.Ch) {a b} (e : wtL (𝔣.up l) a = wtL (𝔣.up l) b) :
    wtL (𝔣.up l') a = wtL (𝔣.up l') b := by
  rcases a with a | a <;> rcases b with b | b <;>
    simp only [wtL, Fam.up, Sum.elim_inl, Sum.elim_inr, neg_inj] at e ⊢ <;>
    obtain ⟨h1, h2⟩ := hl (𝔣.β.blk a) (𝔣.β.blk b)
  · rw [of_not_not (mt h2 (not_not.2 e))]
  · omega
  · omega
  · rw [of_not_not (mt h2 (not_not.2 e))]
theorem S_eq (hl : 𝔣.Reg l) : localUnipotentRadicalSp v (𝔣.up l') ⊓ parabolicSp v (-𝔣.up l) ⊓ leviSp v 0 = 𝔣.S l l' := by
  refine le_antisymm (fun g h => ⟨h.1.1, mem_uSp.2 fun a b e => ?_⟩) fun g h =>
    ⟨⟨h.1, uSp_le _ h.2⟩, mem_leviSp.2 fun a b e => absurd (by cases a <;> cases b <;> simp [wtL]) e⟩
  rcases e.lt_or_eq with e | e
  · rw [mem_parabolicSp.1 h.1.2 a b e, one_apply_ne fun c => by simp [c] at e]
  · rw [doubledWeight_neg, doubledWeight_neg, neg_inj] at e
    exact mem_uSp.1 h.1.1 a b (doubledWeight_eq_of_regular_eq hl l' e).le
variable (𝔣) in
def RR (l : 𝔣.Ch) (i : Fin 𝔣.β.r) : ℤ := ∑ a ∈ Finset.univ.filter fun a => 𝔣.β.blk a ≠ i,
    ((l i - 𝔣.up l a).sign + (l i + 𝔣.up l a).sign) + (l i).sign * (Fintype.card (𝔣.β.B i) + 1)
theorem exists_mod {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {V : Subgroup G} (hV : IsClosed (V : Set G)) {t : G} (h : ∀ x, x ∈ V ↔ t * x * t⁻¹ ∈ V) :
    ∃ c : ℝ≥0, c ≠ 0 ∧ IsMod V t c := by
  have := locallyCompactSpace_closed_subgroup hV
  let α := cA V t (fun x hx => (h _).2 (by simpa [mul_assoc] using hx)) fun x => (h x).1
  obtain ⟨c, c0, e⟩ := haar_eq_smul ((Measure.haar : Measure V).map α) Measure.haar
  refine ⟨c, c0, Measure.haar, inferInstance, fun s hs => ?_⟩
  have := congrArg (fun μ : Measure V => μ {x | x.1 ∈ s}) e
  rw [Measure.map_apply (map_continuous _).measurable (show MeasurableSet {x : V | x.1 ∈ s} from measurable_subtype_coe hs)] at this
  exact this
end SymplecticTransfer.G4
