import AnabelianGeometry.Foundations.Statements.ProductFormula.Invariants
import AnabelianGeometry.Foundations.LFunctions.BrauerInduction.LocalFrobenius
import AnabelianGeometry.Foundations.Valuations.DecompositionGroup.FiniteResidueField
import AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.Main
import AnabelianGeometry.Foundations.LFunctions.GroupRingDeterminant.ConstantFieldCardinality
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.GeometricIndexFinite
open HE HR LocalFrobenius ComapCoprimePartFixed 
variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {H H₁ : Subgroup (GK K)} {Z : ValuationSubringSet K} {d n : ℕ}
  {f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d} {F g a : GK K} {s : ClosureValuationSubring K}
theorem mem_ge : g ∈ GeometricGaloisSubgroup₇ p H ↔ g ∈ barPart p H := by
  unfold GeometricGaloisSubgroup₇; rw [Subgroup.mem_inf, mem_fixingSubgroup_iff]; rfl
theorem ks (g : GK K) {x : Cl K} (h : x ∈ kSet (K := K) p) : g x ∈ kSet (K := K) p := by
  obtain ⟨n, hn, hx⟩ := h
  exact ⟨n, hn, by rw [← map_pow, hx]⟩
theorem ge_le : GeometricGaloisSubgroup₇ p H ≤ H := inf_le_left
theorem conj_mem_geometricSubgroup (hg : g ∈ GeometricGaloisSubgroup₇ p H) (h : a * g * a⁻¹ ∈ H₁) : a * g * a⁻¹ ∈ GeometricGaloisSubgroup₇ p H₁ :=
  mem_ge.2 ⟨h, fun x hx => by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, (mem_ge.1 hg).2 _ (ks _ hx), ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]⟩
def ActsOnConstantsAsFrobeniusPow (p : ℕ) (g : GK K) (n : ℕ) : Prop := ∀ x ∈ kSet (K := K) p, g x = x ^ p ^ n
theorem actsAsFrobeniusPow_mul₂ {m : ℕ} (h : ActsOnConstantsAsFrobeniusPow p g n) (h' : ActsOnConstantsAsFrobeniusPow p a m) : ActsOnConstantsAsFrobeniusPow p (g * a) (n + m) := fun x hx => by
  rw [AlgEquiv.mul_apply, h' x hx, map_pow, h x hx, ← pow_mul, ← pow_add]
theorem actsAsFrobeniusPow_zero_of_geometric (h : g ∈ GeometricGaloisSubgroup₇ p H) : ActsOnConstantsAsFrobeniusPow p g 0 := fun x hx => by simpa using (mem_ge.1 h).2 x hx
theorem actsAsFrobeniusPow_geometric_mul (h : g ∈ GeometricGaloisSubgroup₇ p H) (h' : ActsOnConstantsAsFrobeniusPow p a n) : ActsOnConstantsAsFrobeniusPow p (g * a) n := by simpa using actsAsFrobeniusPow_mul₂ (actsAsFrobeniusPow_zero_of_geometric h) h'
theorem ge_div (h : ActsOnConstantsAsFrobeniusPow p g n) (h' : ActsOnConstantsAsFrobeniusPow p a n) (hm : g * a⁻¹ ∈ H) : g * a⁻¹ ∈ GeometricGaloisSubgroup₇ p H := mem_ge.2 ⟨hm, fun x hx => by
  rw [AlgEquiv.mul_apply, h _ (ks _ hx), ← h' _ (ks _ hx), ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]⟩
theorem act_iff : act g s = s ↔ ∀ x, g x ∈ s ↔ x ∈ s := by
  refine ⟨fun h x => ?_, fun h => ?_⟩
  · conv_lhs => rw [← h]
    rw [mem_act, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  · ext x; rw [mem_act, ← h, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
theorem act_i (h : act g s = s) : act g⁻¹ s = s := by conv_lhs => rw [← h, act_inv]
theorem chp (hB : IsFunctionFieldCharPrimeToEll l p ka K) : CharP (Cl K) p := by
  obtain ⟨hp, -, _, _, hK⟩ := hB
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  infer_instance
theorem near (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hs : s ≠ ⊤) {x : Cl K} (hx : x ∈ s) : ∃ c ∈ kSet (K := K) p, s.valuation (x - c) < 1 := by
  have := chp hB
  obtain ⟨hp, -, _, _, hK⟩ := hB
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have := finite_residueField_below hK s hs
  have := Fintype.ofFinite (IsLocalRing.ResidueField (below s))
  have : CharP (IsLocalRing.ResidueField (below s)) p := by
    rw [CharP.charP_iff_prime_eq_zero hp, ← map_natCast (IsLocalRing.residue (below s)),
      show (p : below s) = 0 from Subtype.ext (by simp), map_zero]
  obtain ⟨m, -, hm⟩ := FiniteField.card (IsLocalRing.ResidueField (below s)) p
  exact FamCut.exists_const_congr_of_finite_residueField s (d := m) (by unfold DegIs; rw [Nat.card_eq_fintype_card, hm]) hx
theorem frob (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hs : s ≠ ⊤) (h : act g s = s) (hp : ActsOnConstantsAsFrobeniusPow p g n) (x : Cl K) (hx : x ∈ s) : s.valuation (g x - x ^ p ^ n) < 1 := by
  have := chp hB
  have : Fact p.Prime := ⟨hB.1⟩
  obtain ⟨c, hc, e⟩ := near hB hs hx
  have : g x - x ^ p ^ n = g (x - c) - (x - c) ^ p ^ n := by rw [map_sub, hp c hc, sub_pow_char_pow]; ring
  rw [this]
  refine Valuation.map_sub_lt _ (val_keep g s (act_iff.1 h) _ e) ?_
  rw [map_pow]; exact pow_lt_one₀ zero_le e (pow_ne_zero _ hB.1.ne_zero)
theorem kin (hB : IsFunctionFieldCharPrimeToEll l p ka K) {c : Cl K} (hc : c ∈ kSet (K := K) p) : c ∈ s := by
  by_cases h : c = 0
  · simp [h]
  rw [← s.valuation_le_one_iff, FamCut.valuation_eq_one_of_mem_constants₂ hB.1 s hc h]
theorem actsAsFrobeniusPow_of_valuation_lt_one (hB : IsFunctionFieldCharPrimeToEll l p ka K) (h : ∀ x ∈ s, s.valuation (g x - x ^ p ^ n) < 1) : ActsOnConstantsAsFrobeniusPow p g n := fun c hc => by
  have := chp hB
  have : Fact p.Prime := ⟨hB.1⟩
  by_contra e
  have k : g c - c ^ p ^ n ∈ ConstantSubfieldAlgClosed.kSub (F := K) p := sub_mem (ks g hc) (pow_mem hc _)
  exact (h c (kin hB hc)).ne (FamCut.valuation_eq_one_of_mem_constants₂ hB.1 s k (sub_ne_zero.2 e))
theorem fr_iff (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hs : s ≠ ⊤) (hn : 1 ≤ n) : Fr p g s n ↔ act g s = s ∧ ActsOnConstantsAsFrobeniusPow p g n :=
  ⟨fun h => ⟨act_iff.2 h.2.1, actsAsFrobeniusPow_of_valuation_lt_one hB h.2.2⟩, fun h => ⟨hn, act_iff.1 h.1, frob hB hs h.1 h.2⟩⟩
theorem in_iff (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hs : s ≠ ⊤) : InertAt g s ↔ act g s = s ∧ ActsOnConstantsAsFrobeniusPow p g 0 :=
  ⟨fun h => ⟨act_iff.2 h.1, actsAsFrobeniusPow_of_valuation_lt_one hB (by simpa using h.2)⟩, fun h => ⟨act_iff.1 h.1, by simpa using frob hB hs h.1 h.2⟩⟩
theorem ge_in (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hs : s ≠ ⊤) (h : InertAt g s) (hg : g ∈ H) : g ∈ GeometricGaloisSubgroup₇ p H :=
  mem_ge.2 ⟨hg, by simpa [ActsOnConstantsAsFrobeniusPow] using ((in_iff hB hs).1 h).2⟩
theorem mem_inertiaOff_of_act_eq (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hs : IsPlaceOff Z s) (hg : g ∈ GeometricGaloisSubgroup₇ p H) (h : act g s = s) : g ∈ InertiaOff₂ Z :=
  ⟨s, hs, (in_iff hB hs.1).2 ⟨h, actsAsFrobeniusPow_zero_of_geometric hg⟩⟩
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.GeometricIndexFinite
