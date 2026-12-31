import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.OpenSubgroupsSurfaceGroups
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.UnipotentMatrices
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceRelation.RingFiltration
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Derivations.InnerDerivations

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace MvPowerSeries
variable {p : ℕ} [Fact p.Prime]
theorem coeff_mul_single_one_and_two {σ : Type} (i : σ) (a b : PS p σ) : (a * b) (.single i 1) = a 0 * b (.single i 1) + a (.single i 1) * b 0 ∧
    (a * b) (.single i 2) = a 0 * b (.single i 2) + a (.single i 1) * b (.single i 1) + a (.single i 2) * b 0 := by
  classical
  constructor
  · show coeff _ (a * b) = _
    rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map, Finset.Nat.sum_antidiagonal_succ]
    simp [coeff_apply]
  · show coeff _ (a * b) = _
    rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
    simp [coeff_apply, add_assoc]
theorem hom_mem_span_heisenberg_factors : M.ForAllGroupsWithGenerators fun p _ V _ _ _ _ => ∀ φ : V → ℂ_[p], Continuous φ → (∀ x y, φ (x * y) = φ x + φ y) → φ ∈ Submodule.span ℂ_[p]
    {a : V → ℂ_[p] | Continuous a ∧ (∀ x y, a (x * y) = a x + a y) ∧ ∃ (b f : V → ℂ_[p]) (v : V), Continuous b ∧ (∀ x y, b (x * y) = b x + b y) ∧ Continuous f ∧
      (∀ x y, f (x * y) = f x + f y + a x * b y) ∧ a v = 0 ∧ b v ≠ 0} := by
  classical
  intro p _ V _ _ _ _ _ _ g a b hP sf φ c h
  obtain ⟨ch, d, u1, u2, u3⟩ := M.unipotent_matrix_property_of_filtration A.ring_filtration_property p V g a b hP sf
  have e0 : ∀ v, ch v 0 = 1 := fun v => ((u2 0).2 v).2
  have e1 : ∀ i x y, ch (x * y) (.single i 1) = ch x (.single i 1) + ch y (.single i 1) := fun i x y => by
    rw [map_mul, (coeff_mul_single_one_and_two i _ _).1, e0, e0]; ring
  have e2 : ∀ i j, ch (Sum.elim a b j) (.single i 1) = if i = j then 1 else 0 := fun i j => by
    rw [u1]
    show coeff (.single i 1) (1 + X j : PS p _) = _
    simp [coeff_one, coeff_X, Finsupp.single_left_inj]
  have : φ = ∑ i, φ (Sum.elim a b i) • fun v => ch v (.single i 1) := by
    obtain ⟨D, hD⟩ : ∃ D : V →* Multiplicative ℂ_[p], ∀ v, (D v).toAdd = φ v - ∑ i, φ (Sum.elim a b i) * ch v (.single i 1) :=
      ⟨.mk' (fun v => .ofAdd (φ v - ∑ i, φ (Sum.elim a b i) * ch v (.single i 1))) fun x y => by
        rw [← ofAdd_add]; simp only [h, e1, mul_add, Finset.sum_add_distrib]; congr 1; ring, fun _ => rfl⟩
    have k : ∀ v, v ∈ D.ker ↔ φ v = ∑ i, φ (Sum.elim a b i) * ch v (.single i 1) := fun v => by
      rw [← sub_eq_zero, ← hD]; rfl
    funext v
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine (k v).1 (M.mk_dense hP sf D.ker ?_ (fun j => (k _).2 (by simp only [e2]; simp [-Fintype.sum_sum_type])) v)
    convert isClosed_eq c (continuous_finsetSum Finset.univ fun i _ => (continuous_const (y := φ (Sum.elim a b i))).mul (u2 (.single i 1)).1)
    exact Set.ext k
  rw [this]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(u2 _).1, e1 i, ?_⟩)
  obtain ⟨j, j1, j2, -⟩ := M.mk_four sf.1 i i.swap i
  obtain ⟨w1, w2, w3⟩ := u3 j i.swap
  have d0 : ∀ v, d j i.swap v 0 = 0 := fun v => ((w2 0).2 v).2
  refine ⟨fun v => d j i.swap v (.single i 1), fun v => d j i.swap v (.single i 2), Sum.elim a b j, (w2 _).1, fun x y => ?_, (w2 _).1, fun x y => ?_, ?_, ?_⟩
  · beta_reduce
    rw [w1]
    show _ + (ch x * _) _ = _
    rw [(coeff_mul_single_one_and_two i _ _).1, e0, d0]; ring
  · beta_reduce
    rw [w1]
    show _ + (ch x * _) _ = _
    rw [(coeff_mul_single_one_and_two i _ _).2, e0, d0]; ring
  · simp only [e2, if_neg j1.symm]
  · simp only [w3, if_pos, if_neg j2, sub_zero]
    show coeff (.single i 1) (M.fx p i.swap) ≠ _
    rcases i with i | i <;> simp [M.fx, coeff_X]
variable {X : Fr p} {V : Subgroup X.Q}
def isClassTwoFunction (V : Subgroup X.Q) (f a b a' b' : X.F) : Prop := IsZeroExtendedHom V a ∧ IsZeroExtendedHom V b ∧ IsZeroExtendedHom V a' ∧ IsZeroExtendedHom V b' ∧ Continuous f ∧ (∀ x ∉ V, f x = 0) ∧
  ∀ x ∈ V, ∀ y ∈ V, f (x * y) = f x + f y + a x * b y + a' x * b' y
theorem zeroExtendedHom_mem_span_classTwo_factors (o : IsOpen (V : Set X.Q)) {φ : X.F} (h : IsZeroExtendedHom V φ) : φ ∈ Submodule.span ℂ_[p] {a | ∃ b f, ∃ v ∈ V, isClassTwoFunction V f a b 0 0 ∧ a v = 0 ∧ b v ≠ 0} := by
  classical
  obtain ⟨hP, g, a, b, sf⟩ := M.isProPSurfaceGroup_of_isOpen_subgroup X V o
  have := OpenImageReduction.compactSpace_open_subgroup o
  obtain ⟨E, hE⟩ : ∃ E : (V → ℂ_[p]) →ₗ[ℂ_[p]] X.F, ∀ f q, E f q = if h : q ∈ V then f ⟨q, h⟩ else 0 :=
    ⟨⟨⟨fun f q => if h : q ∈ V then f ⟨q, h⟩ else 0, fun _ _ => funext fun q => by by_cases h : q ∈ V <;> simp [h]⟩, fun _ _ => funext fun q => by
      by_cases h : q ∈ V <;> simp [h]⟩, fun _ _ => rfl⟩
  have e1 : ∀ f (v : V), E f v = f v := fun f v => by simp [hE]
  have e0 : ∀ f, ∀ x ∉ V, E f x = 0 := fun f x n => (hE f x).trans (dif_neg n)
  have c : ∀ f, Continuous f → Continuous (E f) := fun f h => continuousOn_univ.1 (Set.union_compl_self (V : Set X.Q) ▸ ContinuousOn.union_of_isOpen
      (continuousOn_iff_continuous_domRestrict.2 (h.congr fun v => (e1 f v).symm)) (continuousOn_const.congr (e0 f)) o
      (V.isClosed_of_isOpen o).isOpen_compl)
  have k : ∀ f, Continuous f → (∀ x y, f (x * y) = f x + f y) → IsZeroExtendedHom V (E f) := fun f u w => ⟨c f u, e0 f, fun x s y t => by
    lift x to V using s; lift y to V using t; rw [← Subgroup.coe_mul, e1, e1, e1, w]⟩
  have z : IsZeroExtendedHom V (0 : X.F) := ⟨continuous_const, fun _ _ => rfl, by simp⟩
  have := Submodule.mem_map_of_mem (f := E) (hom_mem_span_heisenberg_factors p V g a b hP sf (fun v => φ v) (h.1.comp continuous_subtype_val) fun x y => h.2.2 x x.2 y y.2)
  rw [Submodule.map_span, show E (fun v => φ v) = φ from funext fun q => by rw [hE]; split_ifs with y; exacts [rfl, (h.2.1 q y).symm]] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨a, ⟨a1, a2, b, f, v, b1, b2, f1, f2, v1, v2⟩, rfl⟩
  refine ⟨E b, E f, v, v.2, ⟨k _ a1 a2, k _ b1 b2, z, z, c f f1, e0 f, fun x s y t => ?_⟩, by rwa [e1], by rwa [e1]⟩
  lift x to V using s; lift y to V using t
  rw [← Subgroup.coe_mul, e1, e1, e1, e1, e1, f2]; simp
def subgroupIndicator (V : Subgroup X.Q) : X.F := (V : Set X.Q).indicator 1
theorem subgroupIndicator_of_mem {x} (h : x ∈ V) : subgroupIndicator V x = 1 := Set.indicator_of_mem h _
theorem subgroupIndicator_of_notMem {x} (h : x ∉ V) : subgroupIndicator V x = 0 := Set.indicator_of_notMem h _
theorem polynomial_succ_of_differences {c} {f : X.F} (k : Continuous f) (h : ∀ x ∈ V, IsKilledByAugmentationPower V c ((fun y => f (x * y)) - f)) : IsKilledByAugmentationPower V (c + 1) f := ⟨k, fun l u v => by
  obtain rfl | ⟨l, x, rfl⟩ := l.eq_nil_or_concat'
  · simp at u
  · rw [iteratedDifference_concat_eq_sub]
    exact (h x (v x (by simp))).2 l (by simpa using u) fun z w => v z (by simp [w])⟩
theorem subgroupIndicator_locallyConstant (o : IsOpen (V : Set X.Q)) : IsLocallyConstant (subgroupIndicator V) ∧ IsKilledByAugmentationPower V 1 (subgroupIndicator V) := by
  have : IsLocallyConstant (subgroupIndicator V) := (LocallyConstant.indicator (1 : LocallyConstant X.Q ℂ_[p]) ⟨V.isClosed_of_isOpen o, o⟩).isLocallyConstant
  refine ⟨this, polynomial_succ_of_differences this.continuous fun x m => ?_⟩
  suffices (fun y => subgroupIndicator V (x * y)) = subgroupIndicator V by rw [this, sub_self]; exact (evP V 0).zero_mem
  funext y
  by_cases n : y ∈ V
  · rw [subgroupIndicator_of_mem n, subgroupIndicator_of_mem (V.mul_mem m n)]
  · rw [subgroupIndicator_of_notMem n, subgroupIndicator_of_notMem (mt (V.mul_mem_cancel_left m).1 n)]
variable {f a b a' b' : X.F}
theorem classTwo_left_translate (q : isClassTwoFunction V f a b a' b') {x} (m : x ∈ V) : (fun v => f (x * v)) = f + (f x • subgroupIndicator V + a x • b + a' x • b') := funext fun y => by
  obtain ⟨-, q2, -, q4, -, q6, q7⟩ := q
  by_cases n : y ∈ V
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, subgroupIndicator_of_mem n, q7 x m y n]; ring
  · simp [subgroupIndicator_of_notMem n, q2.2.1 y n, q4.2.1 y n, q6 y n, q6 _ (mt (V.mul_mem_cancel_left m).1 n)]
theorem classTwo_right_translate (q : isClassTwoFunction V f a b a' b') {x} (m : x ∈ V) : (fun v => f (v * x)) = f + (f x • subgroupIndicator V + b x • a + b' x • a') := funext fun y => by
  obtain ⟨q2, -, q4, -, -, q6, q7⟩ := q
  by_cases n : y ∈ V
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, subgroupIndicator_of_mem n, q7 y n x m]; ring
  · simp [subgroupIndicator_of_notMem n, q2.2.1 y n, q4.2.1 y n, q6 y n, q6 _ (mt (V.mul_mem_cancel_right m).1 n)]
theorem classTwo_of_hom (h : IsZeroExtendedHom V f) : isClassTwoFunction V f 0 0 0 0 :=
  have z : IsZeroExtendedHom V (0 : X.F) := ⟨continuous_const, fun _ _ => rfl, by simp⟩
  ⟨z, z, z, z, h.1, h.2.1, by simpa using h.2.2⟩
theorem polynomial_two_of_isOpen_of_isZeroExtendedHom (o : IsOpen (V : Set X.Q)) (h : IsZeroExtendedHom V f) : IsKilledByAugmentationPower V 2 f := polynomial_succ_of_differences h.1 fun x m => by
  rw [classTwo_left_translate (classTwo_of_hom h) m]
  simpa using (show IsKilledByAugmentationPower V 1 _ from (evP V 1).smul_mem (f x) (subgroupIndicator_locallyConstant o).2)
theorem polynomial_three_of_isClassTwoFunction (o : IsOpen (V : Set X.Q)) (q : isClassTwoFunction V f a b a' b') : IsKilledByAugmentationPower V 3 f := polynomial_succ_of_differences q.2.2.2.2.1 fun x m => by
  rw [classTwo_left_translate q m, add_sub_cancel_left]
  exact (evP V 2).add_mem ((evP V 2).add_mem ((evP V 2).smul_mem _ (polynomialOnSubgroup_mono (subgroupIndicator_locallyConstant o).2 le_rfl one_le_two)) ((evP V 2).smul_mem _ (polynomial_two_of_isOpen_of_isZeroExtendedHom o q.2.1)))
    ((evP V 2).smul_mem _ (polynomial_two_of_isOpen_of_isZeroExtendedHom o q.2.2.2.1))
theorem isPolynomialInHomsOn_of_isZeroExtendedHom (h : IsZeroExtendedHom V f) : IsPolynomialInHomsOn V f := Algebra.subset_adjoin ⟨h.1.comp continuous_subtype_val, fun u v => h.2.2 u u.2 v v.2⟩
theorem isPolynomialInHomsOn_difference_of_classTwo (q : isClassTwoFunction V f a b a' b') (y) (m : y ∈ V) : IsPolynomialInHomsOn V fun v => f (v * y) - f v := by
  convert add_mem (add_mem (algebraMap_mem _ (f y)) (Subalgebra.smul_mem _ (isPolynomialInHomsOn_of_isZeroExtendedHom q.1) (b y))) (Subalgebra.smul_mem _ (isPolynomialInHomsOn_of_isZeroExtendedHom q.2.2.1) (b' y)) using 1
  unfold IsPolynomialInHomsOn
  congr! 1
  funext v
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, q.2.2.2.2.2.2 v v.2 y m, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]; ring
def isCompatibleOperator (V : Subgroup X.Q) (T : X.F →ₗ[ℂ_[p]] X.F) : Prop := T (subgroupIndicator V) = 0 ∧ ∀ c f, IsKilledByAugmentationPower V c f → IsKilledByAugmentationPower V c (T f) ∧ ((∀ x ∉ V, f x = 0) → ∀ x ∉ V, T f x = 0) ∧
  ∀ x y, T f (x * y) = T (fun v => f (v * y)) x + T (fun v => f (x * v)) y
variable {T : X.F →ₗ[ℂ_[p]] X.F}
theorem compatibleOperator_classTwo_mul (o : IsOpen (V : Set X.Q)) (t : isCompatibleOperator V T) (q : isClassTwoFunction V f a b 0 0) : Continuous (T f) ∧ (∀ x ∉ V, T f x = 0) ∧
    ∀ x ∈ V, ∀ y ∈ V, T f (x * y) = T f x + T f y + T a x * b y + a x * T b y := by
  obtain ⟨t1, t2, t3⟩ := t.2 3 f (polynomial_three_of_isClassTwoFunction o q)
  refine ⟨t1.1, t2 q.2.2.2.2.2.1, fun x m y n => ?_⟩
  rw [t3, classTwo_left_translate q m, classTwo_right_translate q n]
  simp [t.1]; ring
theorem isZeroExtendedHom_apply_of_isCompatibleOperator (o : IsOpen (V : Set X.Q)) (t : isCompatibleOperator V T) (h : IsZeroExtendedHom V f) : IsZeroExtendedHom V (T f) := by simpa [IsZeroExtendedHom] using compatibleOperator_classTwo_mul o t (classTwo_of_hom h)
theorem isClassTwoFunction_apply_of_isCompatibleOperator (o : IsOpen (V : Set X.Q)) (t : isCompatibleOperator V T) (q : isClassTwoFunction V f a b 0 0) : isClassTwoFunction V (T f) (T a) b a (T b) :=
  ⟨isZeroExtendedHom_apply_of_isCompatibleOperator o t q.1, q.2.1, q.1, isZeroExtendedHom_apply_of_isCompatibleOperator o t q.2.1, compatibleOperator_classTwo_mul o t q⟩
def finsuppPointPairing (l : V →₀ ℂ_[p]) : X.F →ₗ[ℂ_[p]] ℂ_[p] where
  toFun f := l.sum fun y x => x * f y
  map_add' _ _ := by simp [mul_add, Finsupp.sum_add]
  map_smul' r _ := by simp [mul_left_comm _ r, Finsupp.mul_sum]
theorem finsuppPointPairing_operator_eq_zero (o : IsOpen (V : Set X.Q)) {T' : X.F →ₗ[ℂ_[p]] X.F} (t : isCompatibleOperator V T) (t' : isCompatibleOperator V T') (cm : ∀ f, IsKilledByAugmentationPower V 3 f → T (T' f) = T' (T f)) (l w : V →₀ ℂ_[p])
    (l0 : finsuppPointPairing l (subgroupIndicator V) = 0) (w0 : finsuppPointPairing w (subgroupIndicator V) = 0) (h : ∀ f, IsKilledByAugmentationPower V 3 f → (∀ x ∉ V, f x = 0) → (∀ y ∈ V, IsPolynomialInHomsOn V fun v => f (v * y) - f v) → ∀ v ∈ V,
      T' f v = finsuppPointPairing l ((fun y => f (y * v)) - f) + finsuppPointPairing w ((fun y => f (v * y)) - f)) (s : IsZeroExtendedHom V f) : finsuppPointPairing l (T f) = 0 := by
  have k : ∀ f a b a' b', isClassTwoFunction V f a b a' b' → T' f = finsuppPointPairing l a • b + finsuppPointPairing l a' • b' + finsuppPointPairing w b • a + finsuppPointPairing w b' • a' := fun f a b a' b' q => funext fun v => by
    by_cases n : v ∈ V
    · rw [h f (polynomial_three_of_isClassTwoFunction o q) q.2.2.2.2.2.1 (isPolynomialInHomsOn_difference_of_classTwo q) v n, classTwo_left_translate q n, classTwo_right_translate q n]
      simp [l0, w0]; ring
    · rw [(t'.2 3 f (polynomial_three_of_isClassTwoFunction o q)).2.1 q.2.2.2.2.2.1 v n]
      simp [q.1.2.1 v n, q.2.1.2.1 v n, q.2.2.1.2.1 v n, q.2.2.2.1.2.1 v n]
  refine (Submodule.span_le (p := LinearMap.ker (finsuppPointPairing l ∘ₗ T))).2 ?_ (zeroExtendedHom_mem_span_classTwo_factors o s)
  rintro a ⟨b, f, v, m, q, v1, v2⟩
  have := congrFun (cm f (polynomial_three_of_isClassTwoFunction o q)) v
  rw [k _ _ _ _ _ q, k _ _ _ _ _ (isClassTwoFunction_apply_of_isCompatibleOperator o t q)] at this
  simp only [map_add, map_smul, map_zero, smul_zero, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, v1, mul_zero] at this
  exact (mul_eq_zero.1 (show finsuppPointPairing l (T a) * b v = 0 by linear_combination -this)).resolve_right v2
end ProPGrothendieck.SurfaceGroupOuterActions.C
