import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.Correspondences.CorrespondenceParts

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open IntermediateField Module Filter Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb chi)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {k : IntermediateField ℚ_[p] (Qb p)} {u y : F} {π : GaloisGroupOverLine k u →* padicAbsGaloisGroup p} {d : GaloisGroupOverLine k u} {m : ℕ}
  {V : Type} [AddCommGroup V] [Module ℚ_[p] V] {ι : V →ₗ[ℚ_[p]] Ge (Qb p)⟮u, y⟯ → ℚ_[p]} {g : GaloisGroupOverLine k u →* End ℚ_[p] V} {H : Type} [AddCommGroup H] [Module ℂ_[p] H] {η : GaloisGroupOverLine k u →* End ℂ_[p] H}
  {Ω' : Type} [Field Ω'] [Algebra (Qb p) Ω'] {r : ℕ} {C : Fin r → IntermediateField (Qb p) Ω'} (P : V →ₛₗ[algebraMap ℚ_[p] ℂ_[p]] H) (B : Set (H →ₗ[ℂ_[p]] CurveHomProduct p C))
attribute [local instance] cpDistribMulAction cpMulAction cpModuleAddMonoid cpModuleAddZeroClass cpDistribSMul qpDistribMulAction qpMulAction
set_option synthInstance.maxHeartbeats 100000
def linearFormOfValues (f : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p]) (T : H →ₗ[ℂ_[p]] CurveHomProduct p C) : V →ₗ[ℚ_[p]] Fin r → PadicGermSpace p (Qb p) Ω' where
  toFun v := linearFormGerms C f (T (P v))
  map_add' _ _ := by rw [map_add, map_add, map_add]
  map_smul' _ _ := by rw [map_smulₛₗ, map_smul, algebraMap_smul, map_smul]; rfl
def linearFormOfValuesSpan : Submodule ℚ_[p] (V →ₗ[ℚ_[p]] Fin r → PadicGermSpace p (Qb p) Ω') := Submodule.span _ {ψ | ∃ f, ∃ T ∈ B, ψ = linearFormOfValues P f T}
variable {P B}
theorem linearFormOfValuesSpan_apply_comm {D : End ℚ_[p] V} {A : End ℚ_[p] (Fin r → PadicGermSpace p (Qb p) Ω')} (h : ∀ f, ∀ T ∈ B, ∀ v, linearFormGerms C f (T (P (D v))) = A (linearFormGerms C f (T (P v)))) {ψ} (m : ψ ∈ linearFormOfValuesSpan P B) (v) : ψ (D v) = A (ψ v) := by
  induction m using Submodule.span_induction with
  | mem _ m => obtain ⟨f, T, m, rfl⟩ := m; exact h f T m v
  | zero => simp
  | add _ _ _ _ a b => simp [a, b]
  | smul _ _ _ a => simp [a]
theorem comp_mem_linearFormOfValuesSpan {D : End ℚ_[p] V} {θ : ℂ_[p]} (h : ∀ v, P (D v) = θ • P v) {ψ} (m : ψ ∈ linearFormOfValuesSpan P B) : ψ ∘ₗ D ∈ linearFormOfValuesSpan P B := by
  induction m using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨f, T, m, rfl⟩ := m
    exact Submodule.subset_span ⟨_, T, m, LinearMap.ext fun v => (congrArg (linearFormGerms C f) (by rw [h, map_smul])).trans (linearFormGerms_smul f θ _)⟩
  | zero => simp
  | add _ _ _ _ a b => exact add_mem a b
  | smul c _ _ a => exact Submodule.smul_mem _ c a
theorem linearFormGerms_mem_iSup_range (sp : Submodule.span ℂ_[p] (Set.range P) = ⊤) {w} (h : w ∈ ⨆ T ∈ B, T.range) (f) : linearFormGerms C f w ∈ ⨆ ψ ∈ linearFormOfValuesSpan P B, ψ.range := by
  rw [iSup_subtype'] at h
  induction h using Submodule.iSup_induction' with
  | mem T _ m =>
    obtain ⟨x, rfl⟩ := m
    have hx : x ∈ Submodule.span ℂ_[p] (Set.range P) := sp ▸ trivial
    induction hx using Submodule.span_induction generalizing f with
    | mem _ m =>
      obtain ⟨v, rfl⟩ := m
      exact Submodule.mem_iSup_of_mem (linearFormOfValues P f T.1) (Submodule.mem_iSup_of_mem (Submodule.subset_span ⟨f, T.1, T.2, rfl⟩) ⟨v, rfl⟩)
    | zero => simp
    | add _ _ _ _ a b => rw [map_add, map_add]; exact add_mem (a f) (b f)
    | smul c _ _ a => rw [map_smul, linearFormGerms_smul]; exact a _
  | zero => simp
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
variable [IsAlgClosed Ω']
theorem linearFormOfValuesSpan_apply_mem_germSpan (rb : CompleteCurveMapsFreeValues) (cv : ∀ i, Cv (C i) ∅) {ψ} (m : ψ ∈ linearFormOfValuesSpan P B) (v i) : ψ v i ∈ GermSpanOfClasses p (C i) := by
  induction m using Submodule.span_induction with
  | mem _ m => obtain ⟨f, T, m, rfl⟩ := m; exact linearFormGerms_mem_germSpanOfClasses rb cv _ _ _
  | zero => simp
  | add _ _ _ _ a b => exact add_mem a b
  | smul c _ _ a => exact Submodule.smul_mem _ c a
variable {σ : GaloisGroupOverLine k u →* Equiv.Perm (Fin r)} {a : GaloisGroupOverLine k u → Fin r → RingAut Ω'} {ρ : GaloisGroupOverLine k u → End ℂ_[p] (CurveHomProduct p C)}
omit [IsAlgClosed Ω'] in
theorem sum_pow_smul_apply_of_eigenvector {L M : Type} [Field L] [AddCommGroup M] [Module L M] {N : ℕ} (α : Fin N → End L M) (D : End L M) (θ : L) (w : M) (h : D w = θ • w) : (∑ t, θ ^ t.1 • α t) w = (∑ t, α t * D ^ t.1) w := by
  have : ∀ n : ℕ, (D ^ n) w = θ ^ n • w := fun n => by
    induction n with
    | zero => simp
    | succ n e => rw [pow_succ', End.mul_apply, e, map_smul, h, smul_smul, pow_succ]
  simp only [LinearMap.sum_apply, End.mul_apply, this, map_smul, LinearMap.smul_apply]
set_option maxHeartbeats 800000 in
theorem exists_matrix_id_on_images (rb : CompleteCurveMapsFreeValues) (cv : ∀ i, Cv (C i) ∅) (sp : Submodule.span ℂ_[p] (Set.range P) = ⊤) {θ : ℂ_[p]} (hθ : IsPrimitiveRoot θ (p ^ (m + 1))) {D ε : End ℂ_[p] (CurveHomProduct p C)} (hD : actsOnGermsByMatrix C id D)
    (h3 : ε ∈ Submodule.span (Subfield.closure {θ}) (CurveCorrespondenceOperators p C)) (h6 : ε.range = ⨆ T ∈ B, T.range) :
    ∃ A, j1M id A ∧ (∀ f w, D w = θ • w → linearFormGerms C f (ε w) = A (linearFormGerms C f w)) ∧ ∀ f w, A (linearFormGerms C f w) ∈ ⨆ ψ ∈ linearFormOfValuesSpan P B, ψ.range := by
  obtain ⟨N, l, hl, hZ⟩ := rootOfUnity_pow_span_and_linearIndependent hθ
  obtain ⟨α, hα, hε⟩ := exists_correspondence_parts_sum_pow_smul cv hZ h3
  obtain ⟨A, mA, eA⟩ : actsOnGermsByMatrix C id (∑ t, α t * D ^ t.1) := (Finset.sum_congr rfl fun t _ => by rw [Rat.cast_one, one_smul] : ∑ t, ((1 : ℚ) : ℂ_[p]) • (α t * D ^ t.1) = _) ▸ actsOnGermsByMatrix_sum_smul Finset.univ (fun _ => 1) fun t => (hα t).pw hD t.1
  refine ⟨A, mA, fun f w h => ?_, fun f w => ?_⟩
  · exact (congrArg _ ((LinearMap.congr_fun hε w).trans (sum_pow_smul_apply_of_eigenvector α D θ w h))).trans (eA f w)
  rw [← eA, LinearMap.sum_apply, map_sum]
  refine sum_mem fun s _ => ?_
  choose M _ hM using hα
  obtain ⟨w', hw⟩ := exists_linearFormGerms_eq_smul cv (linearFormGerms_mem_germSpanOfClasses rb cv f ((D ^ s.1) w))
  have k := linearFormGerms_mem_iSup_range sp (h6.le ⟨w', rfl⟩) (l s)
  rw [hε, LinearMap.sum_apply, map_sum, Finset.sum_eq_single s (fun t _ n => ?_) fun h => (h (Finset.mem_univ _)).elim] at k
  · rwa [LinearMap.smul_apply, linearFormGerms_smul, hM, hw, LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_one, hl, if_pos rfl, one_smul, ← hM] at k
  · rw [LinearMap.smul_apply, linearFormGerms_smul, hM, hw, LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_one, hl, if_neg n, zero_smul, map_zero]
end ProPGrothendieck.AbsoluteGenusZero.N
