import Functoriality.SmallRank.AutomorphicForms.RamanujanInfinitePlaces.SumOfExponents
import Functoriality.SmallRank.RealGroups.ArchimedeanTemperedness.TateFactorOrders
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.TensorPowers
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace CyclicBaseChange.ParameterPairCount
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.Sl ExponentSumReal
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U unitaryNormalisation_unitary f_eq)
open BaseChangeAndInduction.Ar (wOf negateWeights₃)
theorem prs_map_of_injective {X Y : Multiset (ℤ × ℂ)} (g₁ g₂ g₃ : ℤ × ℂ → ℤ × ℂ) (h : ∀ x y, g₁ x + g₂ y = g₃ (x + y))
    (i : Function.Injective g₃) (c : ℤ × ℂ) : projectionDatum (X.map g₁) (Y.map g₂) (g₃ c) = projectionDatum X Y c := by
  have e : ((X.map g₁).bind fun x => (Y.map g₂).map fun y => x + y) = (X.bind fun x => Y.map fun y => x + y).map g₃ := by
    simp only [Multiset.bind_map, Multiset.map_bind, Multiset.map_map, Function.comp_def, h]
  unfold projectionDatum
  rw [e]
  exact Multiset.count_map_eq_count' _ _ i _
theorem prs_add_left (X X' Y : Multiset (ℤ × ℂ)) (c : ℤ × ℂ) : projectionDatum (X + X') Y c = projectionDatum X Y c + projectionDatum X' Y c := by
  simp [projectionDatum, Multiset.add_bind]
theorem prs_add_right (X Y Y' : Multiset (ℤ × ℂ)) (c : ℤ × ℂ) : projectionDatum X (Y + Y') c = projectionDatum X Y c + projectionDatum X Y' c := by
  simp [projectionDatum, Multiset.map_add, Multiset.bind_add]
theorem prs_zero_left (Y : Multiset (ℤ × ℂ)) (c : ℤ × ℂ) : projectionDatum 0 Y c = 0 := by simp [projectionDatum]
theorem prs_zero_right (X : Multiset (ℤ × ℂ)) (c : ℤ × ℂ) : projectionDatum X 0 c = 0 := by simp [projectionDatum]
section
variable {k : Fld} [NumberField k]
theorem complexParam_cons (a : CF k) (A : Isob k) (w : CP k) : TotallyRealFunctoriality.coI (a ::ₘ A) w = a.f.parC w + TotallyRealFunctoriality.coI A w := by simp [TotallyRealFunctoriality.coI]
theorem complexParam_add (A A' : Isob k) (w : CP k) : TotallyRealFunctoriality.coI (A + A') w = TotallyRealFunctoriality.coI A w + TotallyRealFunctoriality.coI A' w := by simp [TotallyRealFunctoriality.coI]
theorem complexParam_zero (w : CP k) : TotallyRealFunctoriality.coI (0 : Isob k) w = 0 := by simp [TotallyRealFunctoriality.coI]
theorem pairs1 (a : CF k) (A : Isob k) (Q : CF k → Isob k) (c : ℤ × ℂ)
    (h : ∀ b ∈ A, ∑ w, projectionDatum (a.f.parC w) (b.f.parC w) c ≤ ∑ w, (TotallyRealFunctoriality.coI (Q b) w).count c) :
    ∑ w, projectionDatum (a.f.parC w) (TotallyRealFunctoriality.coI A w) c ≤ ∑ w, (TotallyRealFunctoriality.coI (A.bind Q) w).count c := by
  induction A using Multiset.induction_on with
  | empty => simp [complexParam_zero, prs_zero_right]
  | cons b A ih =>
    simp only [complexParam_cons, prs_add_right, Finset.sum_add_distrib, Multiset.cons_bind, complexParam_add, Multiset.count_add]
    exact add_le_add (h b (by simp)) (ih fun x m => h x (by simp [m]))
theorem pairs (A₁ A₂ : Isob k) (Q : CF k → CF k → Isob k) (c : ℤ × ℂ)
    (h : ∀ a ∈ A₁, ∀ b ∈ A₂, ∑ w, projectionDatum (a.f.parC w) (b.f.parC w) c ≤ ∑ w, (TotallyRealFunctoriality.coI (Q a b) w).count c) :
    ∑ w, projectionDatum (TotallyRealFunctoriality.coI A₁ w) (TotallyRealFunctoriality.coI A₂ w) c ≤ ∑ w, (TotallyRealFunctoriality.coI (A₁.bind fun a => A₂.bind (Q a)) w).count c := by
  induction A₁ using Multiset.induction_on with
  | empty => simp [complexParam_zero, prs_zero_left]
  | cons a A ih =>
    simp only [complexParam_cons, prs_add_left, Finset.sum_add_distrib, Multiset.cons_bind, complexParam_add, Multiset.count_add]
    exact add_le_add (pairs1 a A₂ (Q a) c (h a (by simp))) (ih fun x m => h x (by simp [m]))
end
theorem fiber {α β : Type} [Fintype α] (W : α → β) (P Q : β → ℕ) (w : β) (hw : ∃ a, W a = w) (h0 : ∀ b, b ≠ w → Q b = 0)
    (h : ∑ a, P (W a) ≤ ∑ a, Q (W a)) : P w ≤ Q w := by
  let S := Finset.univ.filter fun a => W a = w
  have e1 : ∑ a ∈ S, P (W a) = S.card * P w := by
    rw [Finset.sum_congr rfl fun a m => by rw [(Finset.mem_filter.1 m).2], Finset.sum_const, smul_eq_mul]
  have e2 : ∑ a ∈ S, Q (W a) = S.card * Q w := by
    rw [Finset.sum_congr rfl fun a m => by rw [(Finset.mem_filter.1 m).2], Finset.sum_const, smul_eq_mul]
  have e3 : ∑ a, Q (W a) = ∑ a ∈ S, Q (W a) :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun a _ n => h0 _ (by simpa [S] using n)).symm
  have e4 : ∑ a ∈ S, P (W a) ≤ ∑ a, P (W a) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have pos : 0 < S.card := Finset.card_pos.2 ⟨hw.choose, by simp [S, hw.choose_spec]⟩
  exact Nat.le_of_mul_le_mul_left (by rw [← e1, ← e2, ← e3]; exact e4.trans h) pos
section
variable {k : Fld} [NumberField k] [IsTotallyComplex k]
def gs (φ : k →+* ℂ) (x : ℤ × ℂ) : ℤ × ℂ := if φ = (wOf φ).1.embedding then x else (-x.1, x.2)
theorem embeddingSign_add (φ : k →+* ℂ) (x y : ℤ × ℂ) : gs φ x + gs φ y = gs φ (x + y) := by
  unfold gs
  split_ifs
  · rfl
  · refine Prod.ext ?_ rfl
    simp only [Prod.fst_add]; ring
theorem gs_injective (φ : k →+* ℂ) : Function.Injective (gs φ) := fun x y h => by
  unfold gs at h
  split_ifs at h
  · exact h
  · have a := congrArg Prod.fst h
    have b := congrArg Prod.snd h
    exact Prod.ext (by simpa using a) b
theorem gs_zero_neg_half (φ : k →+* ℂ) : gs φ ((0 : ℤ), (-1 / 2 : ℂ)) = (0, -1 / 2) := by
  unfold gs
  split_ifs <;> simp
theorem gs_snd₂ (φ : k →+* ℂ) (x : ℤ × ℂ) : (gs φ x).2 = x.2 := by
  unfold gs
  split_ifs <;> rfl
theorem embeddingParam_eq_map_complexParam {n : ℕ} (π : Cusp k (Fin n)) (φ : k →+* ℂ) : π.parameterAtEmbedding φ = (π.parC (wOf φ)).map (gs φ) := by
  rw [BaseChangeAndInduction.Ar.embeddingParam_eq_ite₂ π φ (wOf φ) rfl]
  unfold gs
  split_ifs
  · simp
  · rfl
theorem pE_eq_map_gs (A : Isob k) (φ : k →+* ℂ) : pE A φ = (TotallyRealFunctoriality.coI A (wOf φ)).map (gs φ) := by
  simp only [pE, TotallyRealFunctoriality.coI, Multiset.map_bind, embeddingParam_eq_map_complexParam]
theorem count_embeddingParam_eq_count_complexParam (A : Isob k) (φ : k →+* ℂ) : (pE A φ).count (0, -1 / 2) = (TotallyRealFunctoriality.coI A (wOf φ)).count (0, -1 / 2) := by
  rw [pE_eq_map_gs]
  conv_lhs => rw [← gs_zero_neg_half φ]
  exact Multiset.count_map_eq_count' _ _ (gs_injective φ) _
theorem prs_parE_eq_prs_parC {n m : ℕ} (π : Cusp k (Fin n)) (ρ : Cusp k (Fin m)) (φ : k →+* ℂ) :
    projectionDatum (π.parameterAtEmbedding φ) (ρ.parameterAtEmbedding φ) (0, -1 / 2) = projectionDatum (π.parC (wOf φ)) (ρ.parC (wOf φ)) (0, -1 / 2) := by
  rw [embeddingParam_eq_map_complexParam, embeddingParam_eq_map_complexParam]
  conv_lhs => rw [← gs_zero_neg_half φ]
  exact prs_map_of_injective _ _ _ (embeddingSign_add φ) (gs_injective φ) _
theorem embeddingParam_twist_abs {n : ℕ} (π : Cusp k (Fin n)) (z : ℂ) (φ : k →+* ℂ) :
    (π.twAbs z).parameterAtEmbedding φ = (π.parameterAtEmbedding φ).map fun x => (x.1, x.2 + z) := by
  rw [embeddingParam_eq_map_complexParam, embeddingParam_eq_map_complexParam, CMBaseChange.ArchimedeanSeparation.complexParameter_twAbs₂ LocalHarmonicAnalysis.locAll.2.1, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun x _ => ?_
  simp only [Function.comp, gs]
  split_ifs <;> rfl
theorem exists_complexParam_of_mem_embeddingParam {n : ℕ} {π : Cusp k (Fin n)} {φ : k →+* ℂ} {x : ℤ × ℂ} (m : x ∈ π.parameterAtEmbedding φ) :
    ∃ y ∈ π.parC (wOf φ), y.2 = x.2 := by
  rw [embeddingParam_eq_map_complexParam] at m
  obtain ⟨y, my, rfl⟩ := Multiset.mem_map.1 m
  exact ⟨y, my, (gs_snd₂ φ y).symm⟩
end
end CyclicBaseChange.ParameterPairCount
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace CyclicBaseChange.ParameterPairCount
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.Sl ExponentSumReal
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U unitaryNormalisation_unitary f_eq)
open BaseChangeAndInduction.Ar (wOf negateWeights₃)
variable {k k₁ : Fld} [NumberField k] [IsCMField k] [NumberField k₁] [IsCMField k₁]
theorem complexParam_bind {ι : Type} (M : Multiset ι) (f : ι → Isob k₁) (w : CP k₁) :
    TotallyRealFunctoriality.coI (M.bind f) w = M.bind fun i => TotallyRealFunctoriality.coI (f i) w := by
  simp only [TotallyRealFunctoriality.coI, Multiset.bind_assoc]
theorem complexParam_normTwist (y : ℝ) (A : Isob k₁) (w : CP k₁) :
    TotallyRealFunctoriality.coI (twA y A) w = (TotallyRealFunctoriality.coI A w).map fun x => (x.1, x.2 + (y : ℂ)) := by
  simp only [TotallyRealFunctoriality.coI, twA, Multiset.bind_map, Multiset.map_bind]
  exact Multiset.bind_congr fun a _ => CMBaseChange.ArchimedeanSeparation.complexParameter_twAbs₂ LocalHarmonicAnalysis.locAll.2.1 _ _ _
theorem lift_sat (I : In) (h : k ≤ k₁) {π ρ : CF k} {B : Isob k} {A₁ A₂ B₁ : Isob k₁} (Q : CF k₁ → CF k₁ → Isob k₁)
    (W : IsWeakTensorProduct₂ {π} {ρ} B) (w₁ : WBC h {π} A₁) (w₂ : WBC h {ρ} A₂) (wB : WBC h B B₁)
    (hQ : ∀ a ∈ A₁, ∀ b ∈ A₂, IsWeakTensorProduct₂ {a} {b} (Q a b)) : (A₁.bind fun a => A₂.bind (Q a)) = B₁ := by
  refine strongMultiplicityOneNonunitary_holds I k₁ _ _ ?_
  have H : ∀ a ∈ A₁.toFinset, ∀ᶠ v in cofinite, ∀ b ∈ A₂.toFinset, satI (Q a b) v = tens (satI {a} v) (satI {b} v) := fun a ma =>
    (Filter.eventually_all_finset _).2 fun b mb => hQ a (Multiset.mem_toFinset.1 ma) b (Multiset.mem_toFinset.1 mb)
  filter_upwards [(Filter.eventually_all_finset _).2 H, w₁, w₂, wB, BaseChangeAndInduction.eventually_placeUnder (h := h) W] with v e1 e2 e3 e4 e5
  have s1 : ∀ a : CF k₁, satI {a} v = sat (a.f.loc v) := fun a => by simp [satI]
  have l : satI (A₁.bind fun a => A₂.bind (Q a)) v = tens (satI A₁ v) (satI A₂ v) := by
    rw [show tens (satI A₁ v) (satI A₂ v) = _ from CMBaseChange.tens_bind A₁ A₂ _ _]
    simp only [isobaricSatake_bind]
    refine Multiset.bind_congr fun a ma => Multiset.bind_congr fun b mb => ?_
    rw [e1 a (Multiset.mem_toFinset.2 ma) b (Multiset.mem_toFinset.2 mb), s1, s1]
  rw [l, e2, e3, e4, e5]
  simp only [tens, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp, mul_pow]
end CyclicBaseChange.ParameterPairCount
end
end
