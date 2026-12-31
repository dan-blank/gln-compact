import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CohomologyStatements
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ShapiroIsomorphism

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]

theorem exists_system_form_eq_index_mul (hP : ProP p Q) {g : ℕ} {A B : Fin g → (⊤ : Subgroup Q)} (hS : SurfSys p ⊤ g A B) (V : Subgroup Q) (hV : IsOpen (V : Set Q)) :
    ∃ (g' : ℕ) (a b : Fin g' → V), SurfSys p V g' a b ∧ ∀ l l', IsHom p ⊤ l → IsHom p ⊤ l' → SecondMomentModules.om p a b l l' = V.index * SecondMomentModules.om p A B l l' := by
  refine IndexPInduction.openSubgroupIndexPInduction_holds Q hP (fun V => ∃ (g' : ℕ) (a b : Fin g' → V), SurfSys p V g' a b ∧ ∀ l l', IsHom p ⊤ l → IsHom p ⊤ l' → SecondMomentModules.om p a b l l' = V.index * SecondMomentModules.om p A B l l')
    ⟨g, A, B, hS, fun l l' _ _ => by simp⟩ ?_ V hV
  rintro U U' hU ⟨g1, a, b, S1, h1⟩ hI
  obtain ⟨g2, a2, b2, S2, h2⟩ := Final.surfaceIndexPStep_holds p Q U U' g1 a b hU hI S1
  refine ⟨g2, a2, b2, S2, fun l l' hl hl' => ?_⟩
  obtain ⟨le, c, -, sj, hc⟩ := hI
  have e : U'.subgroupOf U = c.ker := Subgroup.ext fun x => hc x
  have r : U'.relIndex U = p := by
    rw [Subgroup.relIndex, e, Subgroup.index_ker, MonoidHom.range_eq_top.2 sj]; simp
  rw [h2 l l' (h2_hom_restrict p hl) (h2_hom_restrict p hl'), h1 l l' hl hl', ← Subgroup.relIndex_mul_index le, r]
  push_cast; ring

theorem form_eq_unit_mul_index (hP : ProP p Q) {g : ℕ} {A B : Fin g → (⊤ : Subgroup Q)} (hS : SurfSys p ⊤ g A B) {l m : Q → ℤ_[p]} (hl : IsHom p ⊤ l) (hm : IsHom p ⊤ m) (h1 : SecondMomentModules.om p A B l m = 1)
    {V : Subgroup Q} (hV : IsOpen (V : Set Q)) {h : ℕ} {a b : Fin h → V} (S : SurfSys p V h a b) : ∃ v : ℤ_[p], ‖v‖ = 1 ∧ SecondMomentModules.om p a b l m = v * V.index := by
  obtain ⟨g', a', b', S', e⟩ := exists_system_form_eq_index_mul hP hS V hV
  obtain ⟨y, hy⟩ := surfaceForm_proportional p Q V _ _ a' b' a b S' S.2.1
  obtain ⟨y', hy'⟩ := surfaceForm_proportional p Q V _ _ a b a' b' S S'.2.1
  obtain ⟨c, d, hc, hd, o⟩ := h2_dual_pair p S
  have k := hy c d hc hd
  rw [hy' c d hc hd, o, mul_one] at k
  refine ⟨y, PadicInt.isUnit_iff.1 (IsUnit.of_mul_eq_one y' k.symm), ?_⟩
  rw [hy _ _ (h2_hom_restrict p hl) (h2_hom_restrict p hm), e _ _ hl hm, h1, mul_one]

def isContinuousAdditiveOn₂ (V : Subgroup Q) (f : Q → ℂ_[p]) : Prop := ContinuousOn f V ∧ ∀ x ∈ V, ∀ y ∈ V, f (x * y) = f x + f y

omit [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem exists_dual_basis_continuousAdditiveOn {V : Subgroup Q} (hV : IsOpen (V : Set Q)) {h : ℕ} {x : Fin h ⊕ Fin h → V} (S : IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr)) :
    ∃ π : Fin h ⊕ Fin h → Q → ℤ_[p], (∀ j, IsHom p V (π j)) ∧ (∀ j k, π j (x k) = if k = j then 1 else 0) ∧ ∀ f, isContinuousAdditiveOn₂ V f → ∀ u ∈ V, f u = ∑ j, zC p (π j u) * f (x j) := by
  obtain ⟨π, hπ, he⟩ := ProcyclicUniformWeights.UniformWeights₂.u0_h2_dual p (SurfaceActionWeightCriterion.surfSys_of_sf S)
  refine ⟨π, hπ, fun j k => by rw [← he j k]; cases k <;> rfl, fun f hf u hu => ?_⟩
  refine (ProcyclicUniformWeights.UniformWeights₂.u0_h2_span p hV (SurfaceActionWeightCriterion.surfSys_of_sf S) hπ he (φ := fun v => f v) ⟨hf.1.domRestrict, fun a b => hf.2 _ a.2 _ b.2⟩ ⟨u, hu⟩).trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [mul_comm]; cases j <;> rfl

theorem symplecticForm_family_eq_mul {V : Subgroup Q} (hV : IsOpen (V : Set Q)) {h k : ℕ} {x : Fin h ⊕ Fin h → V} (S : IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr)) (w : Fin k ⊕ Fin k → V) (r : rel (w ∘ .inl) (w ∘ .inr) = 1) :
    ∃ y : ℤ_[p], (∀ l m, IsHom p V l → IsHom p V m → SecondMomentModules.om p (w ∘ .inl) (w ∘ .inr) l m = y * SecondMomentModules.om p (x ∘ .inl) (x ∘ .inr) l m) ∧
      ∀ l m, isContinuousAdditiveOn₂ V l → isContinuousAdditiveOn₂ V m → mu (fun i => l (w i)) (fun i => m (w i)) = zC p y * mu (fun i => l (x i)) (fun i => m (x i)) := by
  obtain ⟨y, hy⟩ := surfaceForm_proportional p Q V _ _ _ _ _ _ (SurfaceActionWeightCriterion.surfSys_of_sf S) r
  obtain ⟨π, hπ, -, d⟩ := exists_dual_basis_continuousAdditiveOn hV S
  refine ⟨y, hy, fun l m hl hm => ?_⟩
  have b : ∀ {k : ℕ} (w : Fin k ⊕ Fin k → V), mu (fun i => l (w i)) (fun i => m (w i)) = ∑ i, ∑ j, l (x i) * m (x j) * zC p (SecondMomentModules.om p (w ∘ .inl) (w ∘ .inr) (π i) (π j)) := fun w => by
    rw [funext fun i => d l hl _ (w i).2, funext fun i => d m hm _ (w i).2]
    refine (SurfaceActionWeightCriterion.sy_sum_mul_sum_mul _ _ (fun j i => zC p (π j (w i))) (fun j i => zC p (π j (w i)))).trans ?_
    simp only [SecondMomentModules.om, map_sum, map_sub, map_mul]
    rfl
  rw [b w, b x]
  simp only [Finset.mul_sum, hy _ _ (hπ _) (hπ _), map_mul, mul_left_comm]

theorem surface_relation_map_eq_one₂ {A B : Type} [Group A] [Group B] (F : A →* B) {h : ℕ} {x : Fin h ⊕ Fin h → A} (r : rel (x ∘ .inl) (x ∘ .inr) = 1) : rel ((F ∘ x) ∘ .inl) ((F ∘ x) ∘ .inr) = 1 := by
  have := congrArg F r
  rw [rel, map_list_prod, List.map_ofFn, map_one] at this
  simpa [rel, Function.comp_def] using this

theorem additive_on_subgroup_conj_eq {A R : Type} [Group A] [AddCommGroup R] {V : Subgroup A} {f : A → R} (hf : ∀ x ∈ V, ∀ y ∈ V, f (x * y) = f x + f y) {g v : A} (hg : g ∈ V) (hv : v ∈ V) : f (g * v * g⁻¹) = f v := by
  have := hf _ (mul_mem (mul_mem hg hv) (inv_mem hg)) g hg
  rw [inv_mul_cancel_right, hf g hg v hv, add_comm] at this
  exact (add_right_cancel this).symm

omit [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem additive_indicator_of_continuousAdditiveOn {V : Subgroup Q} (hV : IsOpen (V : Set Q)) {f : Q → ℂ_[p]} (hf : isContinuousAdditiveOn₂ V f) : IsZeroExtendedHom V ((V : Set Q).indicator f) := by
  refine ⟨?_, fun x hx => Set.indicator_of_notMem hx _, fun x hx y hy => by
    rw [Set.indicator_of_mem (mul_mem hx hy), Set.indicator_of_mem hx, Set.indicator_of_mem hy, hf.2 x hx y hy]⟩
  have c : IsClopen (V : Set Q) := ⟨V.isClosed_of_isOpen hV, hV⟩
  exact continuous_indicator (by simp [c.frontier_eq]) (by rw [c.isClosed.closure_eq]; exact hf.1)

omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem additive_zC_comp_of_IsHom {V : Subgroup Q} {l : Q → ℤ_[p]} (H : IsHom p V l) : isContinuousAdditiveOn₂ V fun v => zC p (l v) :=
  ⟨SurfaceActionWeightCriterion.isometry_zC.continuous.comp_continuousOn H.1, fun a ha b hb => by simp only [H.2 a ha b hb, map_add]⟩

end ProPGrothendieck.IR
