import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.PoleDivisor
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.LogarithmicResidue

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

def extendAlongIndexMap {A B : Type} {T : B → Type} [∀ b, Zero (T b)] (e : A → B) (g : ∀ a, T (e a)) (b : B) : T b :=
  if h : ∃ a, e a = b then cast (congrArg T h.choose_spec) (g h.choose) else 0

theorem extendAlongIndexMap_apply {A B : Type} {T : B → Type} [∀ b, Zero (T b)] {e : A → B} (he : e.Injective) (g : ∀ a, T (e a)) (a : A) :
    extendAlongIndexMap e g (e a) = g a := by
  have : ∀ a' (h : e a' = e a), cast (congrArg T h) (g a') = g a := by
    intro a' h
    obtain rfl := he h
    rfl
  unfold extendAlongIndexMap
  rw [dif_pos ⟨a, rfl⟩]
  exact this _ (Exists.choose_spec (⟨a, rfl⟩ : ∃ a', e a' = e a))

section
variable {I C K : Type} [Field C] [Field K] {𝒰 : Ultrafilter I} {κ : (I → C) →+* K}

theorem ultraproductField_eq_iff_eventually_eq (hk : UltraproductFieldCondition 𝒰 κ) (a b : I → C) : κ a = κ b ↔ ∀ᶠ i in 𝒰, a i = b i := by
  rw [← sub_eq_zero, ← map_sub, hk.2]
  simp only [Pi.sub_apply, sub_eq_zero]

theorem ultrafilter_eventually_iff_of_iff {p : I → Prop} {r : Prop} (h : (∀ᶠ i in 𝒰, p i) ↔ r) : ∀ᶠ i in 𝒰, p i ↔ r := by
  by_cases hr : r
  · filter_upwards [h.mpr hr] with i hi using iff_of_true hi hr
  · filter_upwards [Ultrafilter.eventually_not.mpr (h.not.mpr hr)] with i hi using iff_of_false hi hr

section
variable [CharZero C] [IsAlgClosed C] {M : I → CoordinatisedFunctionField C} {L : CoordinatisedFunctionField K} {f : L.F → ∀ i, (M i).F} {q : L.FunctionFieldPlace → ∀ i, (M i).FunctionFieldPlace} (h : U1 𝒰 κ M L f q)
include h

theorem eventually_forall_place_of_forall (T : ∀ i, (M i).FunctionFieldPlace → Prop) (hT : ∀ P, ∀ᶠ i in 𝒰, T i (q P i)) : ∀ᶠ i in 𝒰, ∀ z, T i z := by
  have : ∀ i, Nonempty (M i).FunctionFieldPlace := fun i => exists_place
  refine ultrafilter_eventually_forall_of_forall_section₂ 𝒰 T fun P => ?_
  obtain ⟨Q, hQ, -⟩ := h.sq P
  filter_upwards [hQ, hT Q] with i h1 h2 using h1 ▸ h2

end

variable {X : I → NodalCurve C} {Y : NodalCurve K} (e : ∀ i, Y.V → (X i).V) (f : ∀ v, (Y.C v).F → ∀ i, ((X i).C (e i v)).F)
  (q : ∀ v, (Y.C v).FunctionFieldPlace → ∀ i, ((X i).C (e i v)).FunctionFieldPlace)
abbrev pointSeq (P : Y.Pt) (i : I) : (X i).Pt := ⟨e i P.1, q _ P.2 i⟩
def functionSeq (a : Y.Fn) (i : I) : (X i).Fn := extendAlongIndexMap (T := fun w => ((X i).C w).F) (e i) fun v => f v (a v) i
variable {e f q} (h : IsNodalCurveUltralimit 𝒰 κ X Y e f q)
include h

theorem eventually_functionSeq_apply : ∀ᶠ i in 𝒰, ∀ a v, functionSeq e f a i (e i v) = f v (a v) i := by
  filter_upwards [h.bij] with i hi a v using extendAlongIndexMap_apply (T := fun w => ((X i).C w).F) hi.1.1 _ v

theorem eventually_functions_ext : ∀ᶠ i in 𝒰, ∀ g g' : (X i).Fn, (∀ v, g (e i v) = g' (e i v)) → g = g' := by
  filter_upwards [h.bij] with i hi g g' hg using funext (hi.1.2.forall.mpr hg)

theorem eventually_functionSeq_hom (a b : Y.Fn) : ∀ᶠ i in 𝒰, functionSeq e f (a + b) i = functionSeq e f a i + functionSeq e f b i ∧
    functionSeq e f (a * b) i = functionSeq e f a i * functionSeq e f b i ∧ functionSeq e f (NodalCurve.d a) i = NodalCurve.d (functionSeq e f a i) ∧
    (∀ v, functionSeq e f a i (e i v) = 0 ↔ a v = 0) ∧ (functionSeq e f a i = 0 ↔ a = 0) := by
  filter_upwards [eventually_functionSeq_apply h, eventually_functions_ext h, eventually_all.mpr fun v => (h.u v).hom (a v) (b v)] with i h1 h2 h3
  have h4 : ∀ v, functionSeq e f a i (e i v) = 0 ↔ a v = 0 := fun v => by rw [h1, (h3 v).2.2.2]
  refine ⟨h2 _ _ fun v => ?_, h2 _ _ fun v => ?_, h2 _ _ fun v => ?_, h4,
    fun h0 => funext fun v => (h4 v).mp (congrFun h0 _), fun h0 => h2 _ _ fun v => (h4 v).mpr (congrFun h0 _)⟩
  · simp only [Pi.add_apply, h1, (h3 v).1]
  · simp only [Pi.mul_apply, h1, (h3 v).2.1]
  · simp only [NodalCurve.d, h1, (h3 v).2.2.1]

theorem eventually_functionSeq_smul (c : I → C) (a : Y.Fn) : ∀ᶠ i in 𝒰, functionSeq e f (κ c • a) i = c i • functionSeq e f a i := by
  filter_upwards [eventually_functionSeq_apply h, eventually_functions_ext h, eventually_all.mpr fun v => (h.u v).hom ((Y.C v).κ (κ c)) (a v),
    eventually_all.mpr fun v => (h.u v).cs c] with i h1 h2 h3 h4
  refine h2 _ _ fun v => ?_
  rw [Pi.smul_apply, h1, h1, Pi.smul_apply, Algebra.smul_def, Algebra.smul_def, (h3 v).2.1, (h4 v).1]

theorem eventually_functionSeq_algebraMap_and_x (c : I → C) : ∀ᶠ i in 𝒰, functionSeq e f (algebraMap K Y.Fn (κ c)) i = algebraMap C (X i).Fn (c i) ∧
    functionSeq e f Y.x i = (X i).x := by
  filter_upwards [eventually_functionSeq_apply h, eventually_functions_ext h, eventually_all.mpr fun v => (h.u v).cs c] with i h1 h2 h4
  exact ⟨h2 _ _ fun v => (h1 _ v).trans (h4 v).1, h2 _ _ fun v => (h1 _ v).trans (h4 v).2.1⟩

theorem eventually_functionSeq_sum {J : Type} (s : Finset J) (a : J → Y.Fn) : ∀ᶠ i in 𝒰, functionSeq e f (∑ j ∈ s, a j) i = ∑ j ∈ s, functionSeq e f (a j) i := by
  induction s using Finset.induction_on with
  | empty => filter_upwards [eventually_functionSeq_hom h 0 0] with i hi using hi.2.2.2.2.mpr rfl
  | insert j s hj ih =>
    filter_upwards [ih, eventually_functionSeq_hom h (a j) (∑ j ∈ s, a j)] with i h1 h2
    rw [Finset.sum_insert hj, Finset.sum_insert hj, h2.1, h1]

theorem eventually_vertexSeq_eq_iff (v w : Y.V) : ∀ᶠ i in 𝒰, e i v = e i w ↔ v = w := h.bij.mono fun _ hi => hi.1.1.eq_iff

theorem eventually_pointSeq_eq_iff (P Q : Y.Pt) : ∀ᶠ i in 𝒰, pointSeq e q P i = pointSeq e q Q i ↔ P = Q := by
  refine ultrafilter_eventually_iff_of_iff ⟨fun h1 => ?_, fun h1 => .of_forall fun i => by rw [h1]⟩
  obtain ⟨v, P⟩ := P
  obtain ⟨w, Q⟩ := Q
  obtain ⟨i, h2, h3⟩ := (h1.and (eventually_vertexSeq_eq_iff h v w)).exists
  obtain rfl := h3.mp (congrArg Sigma.fst h2)
  exact congrArg _ (((h.u v).sq (q v Q)).unique (h1.mono fun i hi => sigma_mk_injective (β := fun w => ((X i).C w).FunctionFieldPlace) hi) (.of_forall fun _ => rfl))

theorem eventually_pointSeq_mem_nodes_iff (P : Y.Pt) : ∀ᶠ i in 𝒰, pointSeq e q P i ∈ Set.range (X i).nd ↔ P ∈ Set.range Y.nd := by
  filter_upwards [h.bij, eventually_all.mpr fun η => eventually_pointSeq_eq_iff h (Y.nd η) P] with i ⟨_, r, hr⟩ h1
  rw [Set.mem_range, r.surjective.exists]
  exact exists_congr fun η => by rw [(hr η).2]; exact h1 η

theorem eventually_functionSeq_order_and_zero (a : Y.Fn) (P : Y.Pt) : ∀ᶠ i in 𝒰, ord (pointSeq e q P i).2 (functionSeq e f a i (pointSeq e q P i).1) = ord P.2 (a P.1) ∧
    formOrder₂ (pointSeq e q P i).2 (functionSeq e f a i (pointSeq e q P i).1) = formOrder₂ P.2 (a P.1) ∧
    NodalCurve.lo (functionSeq e f a i) (pointSeq e q P i) = NodalCurve.lo a P ∧ (NodalCurve.NodalVanishesAt (functionSeq e f a i) (pointSeq e q P i) ↔ NodalCurve.NodalVanishesAt a P) := by
  filter_upwards [eventually_functionSeq_apply h, ((h.u P.1).od (a P.1) P.2).1, eventually_pointSeq_mem_nodes_iff h P, eventually_functionSeq_hom h a a] with i h1 h2 h3 h4
  rw [← h1] at h2
  have h5 : NodalCurve.lo (functionSeq e f a i) (pointSeq e q P i) = NodalCurve.lo a P := by
    unfold NodalCurve.lo
    rw [h2.2, if_congr h3 rfl rfl]
  refine ⟨h2.1, h2.2, h5, ?_⟩
  unfold NodalCurve.NodalVanishesAt
  rw [h5, h4.2.2.2.1]

theorem ultralimit_ev_functionSeq_pointSeq (hk : UltraproductFieldCondition 𝒰 κ) (a : Y.Fn) (P : Y.Pt) : κ (fun i => NodalCurve.ev (functionSeq e f a i) (pointSeq e q P i)) = NodalCurve.ev a P := by
  refine ((ultraproductField_eq_iff_eventually_eq hk _ _).mpr ?_).trans ((h.u P.1).od (a P.1) P.2).2.1
  filter_upwards [eventually_functionSeq_apply h] with i hi
  rw [← hi]
  rfl

variable [CharZero C] [IsAlgClosed C]

theorem eventually_forall_point_of_forall (T : ∀ i, (X i).Pt → Prop) (hT : ∀ P, ∀ᶠ i in 𝒰, T i (pointSeq e q P i)) : ∀ᶠ i in 𝒰, ∀ z, T i z := by
  filter_upwards [h.bij, eventually_all.mpr fun v => eventually_forall_place_of_forall (h.u v) (fun i z => T i ⟨_, z⟩) fun P => hT ⟨v, P⟩]
    with i h1 h2 ⟨w, z⟩
  obtain ⟨v, rfl⟩ := h1.1.2 w
  exact h2 v z

theorem existsUnique_eventually_pointSeq_eq (P : ∀ i, (X i).Pt) : ∃! Q, ∀ᶠ i in 𝒰, pointSeq e q Q i = P i := by
  refine existsUnique_of_exists_of_unique ?_ fun Q Q' h1 h2 => ?_
  · by_contra hn
    obtain ⟨i, hi⟩ := (eventually_forall_point_of_forall h (fun i z => ¬ z = P i) fun Q => Ultrafilter.eventually_not.mpr fun h' => hn ⟨Q, h'⟩).exists
    exact hi _ rfl
  · obtain ⟨i, ⟨a, b⟩, c⟩ := ((h1.and h2).and (eventually_pointSeq_eq_iff h Q Q')).exists
    exact c.mp (a.trans b.symm)

variable [CharZero K] [IsAlgClosed K]

theorem eventually_functionSeq_mem_pointSeq_iff (a : Y.Fn) (P : Y.Pt) :
    ∀ᶠ i in 𝒰, functionSeq e f a i (pointSeq e q P i).1 ∈ (pointSeq e q P i).2.1 ↔ a P.1 ∈ P.2.1 := by
  filter_upwards [eventually_functionSeq_order_and_zero h a P] with i hi
  rw [mem_iff_ord, mem_iff_ord, hi.1]

end
end ProPGrothendieck.NodalCurveReduction
