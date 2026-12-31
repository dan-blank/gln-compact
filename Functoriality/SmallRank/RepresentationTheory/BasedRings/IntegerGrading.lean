import Functoriality.SmallRank.Statements.SatoTate.Defs
section
open Equiv
noncomputable section
namespace SchurFunctorLifts
def spec {n : ℕ} (a : Fin n → ℤ) : IntLaurentPolynomialRing n →+* IntLaurentPolynomialRing 1 := AddMonoidAlgebra.mapDomainRingHom ℤ
  ({ toFun := fun w _ => ∑ i, w i * a i
     map_zero' := by ext; simp
     map_add' := fun v w => by ext; simp [add_mul, Finset.sum_add_distrib] } : W n →+ W 1)
end SchurFunctorLifts
end
end
section
open Filter Finset
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
namespace LatticeIndexMembership
variable {n : ℕ}

theorem I_eq (t : LevelTower₂ n) (m : ℕ) (h : t.Up m) :
    ∀ l ≤ m, (t.L l).I = (t.L 0).I \ (range l).image t.x := by
  intro l
  induction l with
  | zero => intro _; simp
  | succ l ih =>
    intro hl
    have ok := (h l (by omega)).1
    have e1 : (t.L (l + 1)).I = (t.L l).I.erase (t.S l).x := ok.I'
    rw [e1, ih (by omega), range_add_one, image_insert, sdiff_insert]
    rfl

theorem x_mem (t : LevelTower₂ n) (m : ℕ) (h : t.Up m) : ∀ l < m, t.x l ∈ (t.L l).I :=
  fun l hl => (h l hl).1.xI

theorem x_ne (t : LevelTower₂ n) (m : ℕ) (h : t.Up m) {a b : ℕ} (hab : a < b) (hb : b < m) : t.x a ≠ t.x b := by
  intro e
  have h1 := x_mem t m h b hb
  rw [I_eq t m h b hb.le, Finset.mem_sdiff] at h1
  exact h1.2 (mem_image.2 ⟨a, mem_range.2 hab, e⟩)

end LatticeIndexMembership

theorem xI : TowerVariableSets := by
  intro n t m _ h
  refine ⟨LatticeIndexMembership.I_eq t m h, LatticeIndexMembership.x_mem t m h, ?_⟩
  intro a ha b hb e
  have ha' : a < m := by simpa using ha
  have hb' : b < m := by simpa using hb
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd e (LatticeIndexMembership.x_ne t m h hab hb')
  · exact hab
  · exact absurd e.symm (LatticeIndexMembership.x_ne t m h hab ha')

end SchurFunctorLifts.LL
end
end
section
open Filter
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL

theorem pull : Pull := by
  intro n Λ L L' S hyp a' c C hC hpos hle J hJ
  by_contra hcon
  have hav : IsAveragedAdjacency Λ S := by
    obtain ⟨_, _, _, _, h⟩ := hyp
    exact h
  have hz : ∀ j ∈ J, S.X a' j c = 0 := by
    intro j hj
    refine ENNReal.tsum_eq_zero.2 fun w => ?_
    by_cases hw : L.h S.x w = j
    · rw [if_pos hw]
      by_cases h1 : L.Tb (S.rep a' j) w = 0
      · rw [h1, zero_mul]
      · by_cases h2 : S.classMultiplicity₂ w c = 0
        · rw [h2]
          simp
        · exact absurd ⟨j, hj, w, hw, pos_iff_ne_zero.2 h1, Nat.pos_of_ne_zero h2⟩ hcon
    · rw [if_neg hw]
  have h0 : Λ.L (fun j => S.X a' j c) = 0 :=
    Λ.lim1 _ ⟨C, hC, hle⟩ (Filter.mem_of_superset hJ hz)
  rw [hav a' c, h0] at hpos
  exact lt_irrefl _ hpos

end SchurFunctorLifts.LL

end
end
section
open Filter Topology Finset
open scoped ENNReal
noncomputable section
namespace SchurFunctorLifts.LL.DensityOneMeans

def U : Ultrafilter ℕ := hyperfilter ℕ
theorem U_le : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
def ul (f : ℕ → ℝ≥0∞) : ℝ≥0∞ := (U.map f).lim
theorem tendsto_ultrafilterLimit (f : ℕ → ℝ≥0∞) : Tendsto f U (𝓝 (ul f)) := (U.map f).le_nhds_lim
theorem ultralimit_eq_of_tendsto {f : ℕ → ℝ≥0∞} {a : ℝ≥0∞} (h : Tendsto f U (𝓝 a)) : ul f = a :=
  tendsto_nhds_unique (tendsto_ultrafilterLimit f) h
theorem ultrafilterLimit_mono {f g : ℕ → ℝ≥0∞} (h : ∀ᶠ K in (U : Filter ℕ), f K ≤ g K) : ul f ≤ ul g :=
  le_of_tendsto_of_tendsto (tendsto_ultrafilterLimit f) (tendsto_ultrafilterLimit g) h

def e (K : ℕ) : ℝ≥0∞ := 2 * (K : ℝ≥0∞)⁻¹
theorem e_t : Tendsto e atTop (𝓝 0) := by
  have := ENNReal.Tendsto.const_mul (a := 2) ENNReal.tendsto_inv_nat_nhds_zero (Or.inr (by simp))
  show Tendsto (fun K : ℕ => 2 * (K : ℝ≥0∞)⁻¹) atTop (𝓝 0)
  simpa using this
theorem e_U : Tendsto e U (𝓝 0) := e_t.mono_left U_le

def cK (K : ℕ) : ℝ≥0∞ := 2 * ((K : ℝ≥0∞)⁻¹ * ((K : ℝ≥0∞) + 1)⁻¹)
def w (K j : ℕ) : ℝ≥0∞ := ((K - j : ℕ) : ℝ≥0∞) * cK K

theorem inv2 (K : ℕ) : ((K : ℝ≥0∞) + 1)⁻¹ ≤ (K : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.2 le_self_add
theorem w_le (K j : ℕ) : w K j ≤ e K := by
  have h1 : ((K - j : ℕ) : ℝ≥0∞) ≤ K := by exact_mod_cast Nat.sub_le K j
  unfold w cK e
  calc ((K - j : ℕ) : ℝ≥0∞) * (2 * ((K : ℝ≥0∞)⁻¹ * ((K : ℝ≥0∞) + 1)⁻¹))
      ≤ (K : ℝ≥0∞) * (2 * ((K : ℝ≥0∞)⁻¹ * ((K : ℝ≥0∞) + 1)⁻¹)) := by gcongr
    _ = 2 * (((K : ℝ≥0∞) * (K : ℝ≥0∞)⁻¹) * ((K : ℝ≥0∞) + 1)⁻¹) := by ring
    _ ≤ 2 * (1 * (K : ℝ≥0∞)⁻¹) :=
        mul_le_mul' le_rfl (mul_le_mul' (ENNReal.mul_inv_le_one _) (inv2 K))
    _ = _ := by rw [one_mul]
theorem w_anti (K : ℕ) : Antitone (w K) := by
  intro j j' h
  unfold w
  gcongr
theorem nat_sum (K : ℕ) : 2 * ∑ j ∈ range K, (K - j) = K * (K + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_zero]
    rw [mul_add, ih]; ring
theorem sum_w {K : ℕ} (hK : 1 ≤ K) : ∑ j ∈ range K, w K j = 1 := by
  have h0 : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have h1 : (K : ℝ≥0∞) * (K : ℝ≥0∞)⁻¹ = 1 := ENNReal.mul_inv_cancel h0 (by simp)
  have h2 : ((K : ℝ≥0∞) + 1) * ((K : ℝ≥0∞) + 1)⁻¹ = 1 := ENNReal.mul_inv_cancel (by simp) (by simp)
  have h3 : (2 : ℝ≥0∞) * ((∑ j ∈ range K, (K - j) : ℕ) : ℝ≥0∞) = K * ((K : ℝ≥0∞) + 1) := by
    exact_mod_cast nat_sum K
  unfold w
  rw [← Finset.sum_mul, ← Nat.cast_sum]
  unfold cK
  calc ((∑ j ∈ range K, (K - j) : ℕ) : ℝ≥0∞) * (2 * ((K : ℝ≥0∞)⁻¹ * ((K : ℝ≥0∞) + 1)⁻¹))
      = (2 * ((∑ j ∈ range K, (K - j) : ℕ) : ℝ≥0∞)) * ((K : ℝ≥0∞)⁻¹ * ((K : ℝ≥0∞) + 1)⁻¹) := by ring
    _ = ((K : ℝ≥0∞) * (K : ℝ≥0∞)⁻¹) * (((K : ℝ≥0∞) + 1) * ((K : ℝ≥0∞) + 1)⁻¹) := by rw [h3]; ring
    _ = 1 := by rw [h1, h2, one_mul]

theorem abel (v : ℕ → ℝ≥0∞) (hv : Antitone v) (z z' S : ℕ → ℝ≥0∞) (J : ℕ)
    (h : ∀ j, J ≤ j → z j + S (j + 1) ≤ z' j + S j) (m : ℕ) (hm : J ≤ m) :
    ∑ j ∈ Ico J m, v j * z j + v m * S m ≤ ∑ j ∈ Ico J m, v j * z' j + v J * S J := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, Finset.sum_Ico_succ_top hm]
    calc ∑ j ∈ Ico J m, v j * z j + v m * z m + v (m + 1) * S (m + 1)
        ≤ ∑ j ∈ Ico J m, v j * z j + v m * z m + v m * S (m + 1) := by
          gcongr; exact hv (Nat.le_succ m)
      _ = ∑ j ∈ Ico J m, v j * z j + v m * (z m + S (m + 1)) := by rw [mul_add, add_assoc]
      _ ≤ ∑ j ∈ Ico J m, v j * z j + v m * (z' m + S m) :=
          add_le_add le_rfl (mul_le_mul' le_rfl (h m hm))
      _ = (∑ j ∈ Ico J m, v j * z j + v m * S m) + v m * z' m := by rw [mul_add]; ring
      _ ≤ (∑ j ∈ Ico J m, v j * z' j + v J * S J) + v m * z' m := by gcongr
      _ = _ := by ring

def A (z : ℕ → ℝ≥0∞) (J K : ℕ) : ℝ≥0∞ := ∑ j ∈ Ico J K, w K j * z j
def M (z : ℕ → ℝ≥0∞) (J : ℕ) : ℝ≥0∞ := ul (A z J)
def InfimumOfMeans (z : ℕ → ℝ≥0∞) : ℝ≥0∞ := ⨅ J, M z J

theorem M_anti (z : ℕ → ℝ≥0∞) {J J' : ℕ} (h : J ≤ J') : M z J' ≤ M z J :=
  ultrafilterLimit_mono (Eventually.of_forall fun _ => Finset.sum_le_sum_of_subset (Ico_subset_Ico_left h))
theorem Ln_le_of_M_le {z z' : ℕ → ℝ≥0∞} (J0 : ℕ) (h : ∀ J, J0 ≤ J → M z J ≤ M z' J) : InfimumOfMeans z ≤ InfimumOfMeans z' :=
  le_iInf fun J => (iInf_le _ (max J J0)).trans ((h _ (le_max_right _ _)).trans (M_anti _ (le_max_left _ _)))
theorem M_add (z z' : ℕ → ℝ≥0∞) (J : ℕ) : M (z + z') J = M z J + M z' J := by
  have : A (z + z') J = fun K => A z J K + A z' J K := by
    funext K; simp only [A, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  unfold M; rw [this]
  exact ultralimit_eq_of_tendsto ((tendsto_ultrafilterLimit _).add (tendsto_ultrafilterLimit _))
theorem Ln_map_add (z z' : ℕ → ℝ≥0∞) : InfimumOfMeans (z + z') = InfimumOfMeans z + InfimumOfMeans z' := by
  unfold InfimumOfMeans
  rw [ENNReal.iInf_add_iInf]
  · simp only [M_add]
  · intro i j
    exact ⟨max i j, add_le_add (M_anti _ (le_max_left _ _)) (M_anti _ (le_max_right _ _))⟩
theorem T_lim (J : ℕ) : Tendsto (fun K => ∑ j ∈ Ico J K, w K j) U (𝓝 1) := by
  set m := ul (fun K => ∑ j ∈ Ico J K, w K j) with hm
  have ht : Tendsto (fun K => ∑ j ∈ Ico J K, w K j) U (𝓝 m) := tendsto_ultrafilterLimit _
  have hK : ∀ᶠ K in (U : Filter ℕ), J + 1 ≤ K := U_le (eventually_ge_atTop (J + 1))
  have h1 : m ≤ 1 := by
    refine le_of_tendsto ht (hK.mono fun K h => ?_)
    rw [← sum_w (by omega : 1 ≤ K)]
    exact Finset.sum_le_sum_of_subset (fun j hj => by simp at hj ⊢; omega)
  have h2 : (1 : ℝ≥0∞) ≤ m := by
    have ht2 : Tendsto (fun K => ∑ j ∈ Ico J K, w K j + (J : ℝ≥0∞) * e K) U (𝓝 (m + (J : ℝ≥0∞) * 0)) :=
      ht.add (ENNReal.Tendsto.const_mul e_U (Or.inr (by simp)))
    have := ge_of_tendsto ht2 (b := 1) (hK.mono fun K h => ?_)
    · simpa using this
    · rw [← sum_w (by omega : 1 ≤ K), ← Finset.sum_range_add_sum_Ico _ (by omega : J ≤ K), add_comm]
      gcongr
      calc ∑ j ∈ range J, w K j ≤ ∑ _j ∈ range J, e K := Finset.sum_le_sum fun j _ => w_le K j
        _ = _ := by simp
  rwa [le_antisymm h1 h2] at ht
theorem Ln_const_eq (c : ℝ≥0∞) : InfimumOfMeans (fun _ => c) = c := by
  have : ∀ J, M (fun _ => c) J = c := by
    intro J
    have h : A (fun _ => c) J = fun K => (∑ j ∈ Ico J K, w K j) * c := by
      funext K; simp only [A, Finset.sum_mul]
    unfold M; rw [h]
    have := ENNReal.Tendsto.mul_const (b := c) (T_lim J) (Or.inl one_ne_zero)
    rw [one_mul] at this
    exact ultralimit_eq_of_tendsto this
  simp only [InfimumOfMeans, this, iInf_const]
theorem Ln_le_of_telescoping (z z' S : ℕ → ℝ≥0∞) (h1 : ∀ᶠ j in atTop, S j ≠ ∞)
    (h2 : ∀ᶠ j in atTop, z j + S (j + 1) ≤ z' j + S j) : InfimumOfMeans z ≤ InfimumOfMeans z' := by
  obtain ⟨J0, h⟩ := eventually_atTop.1 (h1.and h2)
  refine Ln_le_of_M_le J0 fun J hJ => ?_
  have key : ∀ K, A z J K ≤ A z' J K + e K * S J := by
    intro K
    by_cases hK : J ≤ K
    · have := abel (w K) (w_anti K) z z' S J (fun j hj => (h j (hJ.trans hj)).2) K hK
      calc A z J K ≤ ∑ j ∈ Ico J K, w K j * z j + w K K * S K := le_self_add
        _ ≤ ∑ j ∈ Ico J K, w K j * z' j + w K J * S J := this
        _ ≤ _ := by unfold A; gcongr; exact w_le K J
    · simp [A, Finset.Ico_eq_empty_of_le (not_le.1 hK).le]
  have ht : Tendsto (fun K => A z' J K + e K * S J) U (𝓝 (M z' J + 0 * S J)) :=
    (tendsto_ultrafilterLimit _).add (ENNReal.Tendsto.mul_const e_U (Or.inr (h J hJ).1))
  have : M z J ≤ M z' J + 0 * S J := le_of_tendsto_of_tendsto (tendsto_ultrafilterLimit (A z J)) ht (Eventually.of_forall key)
  simpa using this
theorem Ln_le_Ln_of_eventually_le {z z' : ℕ → ℝ≥0∞} (h : ∀ᶠ j in atTop, z j ≤ z' j) : InfimumOfMeans z ≤ InfimumOfMeans z' :=
  Ln_le_of_telescoping z z' (fun _ => 0) (Eventually.of_forall fun _ => by simp) (by simpa using h)
end SchurFunctorLifts.LL.DensityOneMeans
end
end
section
open Filter Topology Finset
open scoped ENNReal
noncomputable section
namespace SchurFunctorLifts.LL.DensityOneMeans

def DensityOneFilter : Filter ℕ where
  sets := {B | InfimumOfMeans (Bᶜ.indicator 1) = 0}
  univ_sets := by
    have := Ln_const_eq 0
    simpa [Set.indicator_empty] using this
  sets_of_superset := by
    intro B C hB hBC
    refine le_antisymm ?_ (zero_le)
    have h := Ln_le_Ln_of_eventually_le (z := Cᶜ.indicator 1) (z' := Bᶜ.indicator 1) (Eventually.of_forall fun j =>
      Set.indicator_le_indicator_of_subset (Set.compl_subset_compl.2 hBC) (fun _ => zero_le) j)
    exact h.trans (le_of_eq hB)
  inter_sets := by
    intro B C hB hC
    refine le_antisymm ?_ (zero_le)
    have h := Ln_le_Ln_of_eventually_le (z := (B ∩ C)ᶜ.indicator 1) (z' := Bᶜ.indicator 1 + Cᶜ.indicator 1)
      (Eventually.of_forall fun j => by
        by_cases h1 : j ∈ B <;> by_cases h2 : j ∈ C <;> simp [Set.indicator, h1, h2])
    rw [Ln_map_add, show InfimumOfMeans (Bᶜ.indicator 1) = 0 from hB, show InfimumOfMeans (Cᶜ.indicator 1) = 0 from hC, add_zero] at h
    exact h
theorem mem_Dn {B : Set ℕ} : B ∈ DensityOneFilter ↔ InfimumOfMeans (Bᶜ.indicator 1) = 0 := Iff.rfl
instance Dn_ne : DensityOneFilter.NeBot := ⟨fun h => by
  have h1 : (∅ : Set ℕ) ∈ DensityOneFilter := h ▸ Filter.mem_bot
  have h2 := mem_Dn.1 h1
  have h3 : ((∅ : Set ℕ)ᶜ).indicator (1 : ℕ → ℝ≥0∞) = fun _ => 1 := by
    funext j; simp
  rw [h3, Ln_const_eq] at h2
  exact one_ne_zero h2⟩
end SchurFunctorLifts.LL.DensityOneMeans
end
end
section
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace AutomorphicBasedRingConstruction
variable {Y 𝒜 : Type} [CommRing 𝒜]
def cnt (S : Multiset Y) : Y →₀ ℤ := (S.map fun A => Finsupp.single A (1 : ℤ)).sum
theorem cnt_apply [DecidableEq Y] (S : Multiset Y) (A : Y) : cnt S A = S.count A := by
  induction S using Multiset.induction_on with
  | empty => simp [cnt]
  | cons a s ih =>
    unfold cnt at *
    rw [Multiset.map_cons, Multiset.sum_cons, Finsupp.add_apply, ih, Multiset.count_cons, Finsupp.single_apply]
    by_cases h : a = A
    · simp [h, add_comm]
    · simp [h, Ne.symm h]
theorem lc_cnt (β : Y → 𝒜) (S : Multiset Y) : Finsupp.linearCombination ℤ β (cnt S) = (S.map β).sum := by
  simp [cnt, map_multiset_sum]
theorem ex_cnt (f : Y →₀ ℤ) (h : ∀ A, 0 ≤ f A) : ∃ S, cnt S = f := by
  refine ⟨Finsupp.toMultiset (f.mapRange Int.toNat rfl), ?_⟩
  ext A
  simp [cnt_apply, Finsupp.count_toMultiset, h A]
theorem lc_inj (β : Y → 𝒜) (h : ∀ S T : Multiset Y, (S.map β).sum = (T.map β).sum → S = T) :
    Function.Injective (Finsupp.linearCombination ℤ β) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
  obtain ⟨S, hS⟩ := ex_cnt (f.mapRange (max · 0) (by simp)) (by simp)
  obtain ⟨T, hT⟩ := ex_cnt (f.mapRange (fun x => max (-x) 0) (by simp)) (by simp)
  have e : f = cnt S - cnt T := by
    ext A
    simp only [hS, hT, Finsupp.sub_apply, Finsupp.mapRange_apply]
    omega
  rw [e, map_sub, lc_cnt, lc_cnt, sub_eq_zero] at hf
  rw [e, h S T hf, sub_self]
theorem cnt_sum {M : Type} [AddCommMonoid M] (S : Multiset Y) (g : Y → M) :
    ((cnt S).sum fun e m => m.toNat • g e) = (S.map g).sum := by
  rw [Finset.sum_multiset_map_count, Finsupp.sum]
  have hs : (cnt S).support = S.toFinset := by
    ext A; simp [Finsupp.mem_support_iff, cnt_apply]
  rw [hs]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [cnt_apply]; simp
theorem liftM (p : Y → Prop) (S : Multiset Y) (h : ∀ y ∈ S, p y) :
    ∃ S' : Multiset (Subtype p), S'.map Subtype.val = S :=
  ⟨S.pmap Subtype.mk h, by simp [Multiset.map_pmap, Multiset.pmap_eq_map]⟩
theorem sum_map_mul_sum_map_eq_sum_bind (β : Y → 𝒜) (P : Y → Y → Multiset Y) (hP : ∀ x y, β x * β y = ((P x y).map β).sum)
    (S T : Multiset Y) : (S.map β).sum * (T.map β).sum = ((S.bind fun x => T.bind (P x)).map β).sum := by
  rw [Multiset.map_bind, Multiset.sum_bind, ← Multiset.sum_map_mul_right]
  congr 1
  refine Multiset.map_congr rfl fun x _ => ?_
  rw [Multiset.map_bind, Multiset.sum_bind, ← Multiset.sum_map_mul_left]
  congr 1
  exact Multiset.map_congr rfl fun y _ => hP x y
theorem build (β : Y → 𝒜) (P : Y → Y → Multiset Y) (θ : 𝒜 →+* 𝒜) (d : Y → Y) (o p : Y)
    (hi : ∀ S T : Multiset Y, (S.map β).sum = (T.map β).sum → S = T)
    (hP : ∀ x y, β x * β y = ((P x y).map β).sum) (ho : β o = 1) (hθ : ∀ x, θ (β x) = β (d x))
    (hdd : ∀ x, d (d x) = x) (htr : ∀ x y, (P x y).count o = if y = d x then 1 else 0) :
    ∃ (R B : Type) (_ : CommRing R) (D : Dat R B) (cl : B → Y) (p0 : B), Function.Injective cl ∧
      D.π = D.b p0 ∧ cl p0 = p ∧ cl D.o = o ∧ (∀ a, cl (D.d a) = d (cl a)) ∧
      ∀ a c, ∃ S : Multiset B, S.map cl = P (cl a) (cl c) ∧ D.b.repr (D.b a * D.b c) = cnt S := by
  let Bp : Y → Prop := fun y => ∃ (a c : ℕ) (S : Multiset Y), y ∈ S ∧ (S.map β).sum = β p ^ a * β (d p) ^ c
  have oB : Bp o := ⟨0, 0, {o}, by simp, by simp [ho]⟩
  have pB : Bp p := ⟨1, 0, {p}, by simp, by simp⟩
  have PB : ∀ x y z, Bp x → Bp y → z ∈ P x y → Bp z := by
    rintro x y z ⟨a, c, S, hx, hS⟩ ⟨a', c', T, hy, hT⟩ hz
    refine ⟨a + a', c + c', S.bind fun x => T.bind (P x), Multiset.mem_bind.2 ⟨x, hx, Multiset.mem_bind.2 ⟨y, hy, hz⟩⟩, ?_⟩
    rw [← sum_map_mul_sum_map_eq_sum_bind β P hP, hS, hT]; ring
  have dB : ∀ x, Bp x → Bp (d x) := by
    rintro x ⟨a, c, S, hx, hS⟩
    refine ⟨c, a, S.map d, Multiset.mem_map_of_mem d hx, ?_⟩
    have := congrArg θ hS
    rw [map_mul, map_pow, map_pow, hθ, hθ, hdd, map_multiset_sum, Multiset.map_map] at this
    rw [Multiset.map_map, mul_comm, ← this]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun y _ => (hθ y).symm)
  let B := Subtype Bp
  let β' : B → 𝒜 := fun x => β x.1
  have hi' : ∀ S T : Multiset B, (S.map β').sum = (T.map β').sum → S = T := fun S T h =>
    Multiset.map_injective Subtype.val_injective (hi _ _ (by simpa [Multiset.map_map] using h))
  set L := Finsupp.linearCombination ℤ β' with hL
  have Li : Function.Injective L := lc_inj β' hi'
  have Ls : ∀ A, L (Finsupp.single A 1) = β' A := fun A => by simp [hL]
  have cl : ∀ φ : 𝒜 →+ 𝒜, (∀ D, φ (β' D) ∈ LinearMap.range L) → ∀ x ∈ LinearMap.range L, φ x ∈ LinearMap.range L := by
    rintro φ h _ ⟨f, rfl⟩
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g a b => rw [map_add, map_add]; exact add_mem a b
    | single A n => rw [hL, Finsupp.linearCombination_single, map_zsmul]; exact Submodule.smul_mem _ _ (h A)
  have bm : ∀ A, β' A ∈ LinearMap.range L := fun A => ⟨_, Ls A⟩
  have hm : ∀ A C : B, ∃ S : Multiset B, S.map Subtype.val = P A.1 C.1 ∧ β' A * β' C = (S.map β').sum := by
    intro A C
    obtain ⟨S, hS⟩ := liftM Bp (P A.1 C.1) fun z hz => PB _ _ z A.2 C.2 hz
    refine ⟨S, hS, ?_⟩
    rw [hP, ← hS, Multiset.map_map]; rfl
  let R : Subring 𝒜 :=
    { carrier := LinearMap.range L
      mul_mem' := fun {x y} hx hy => cl (AddMonoidHom.mulRight y) (fun A => cl (AddMonoidHom.mulLeft (β' A)) (fun C => by
        obtain ⟨S, -, hS⟩ := hm A C
        exact ⟨cnt S, (lc_cnt β' S).trans hS.symm⟩) y hy) x hx
      one_mem' := ho ▸ bm ⟨o, oB⟩
      add_mem' := fun a b => add_mem a b
      zero_mem' := zero_mem _
      neg_mem' := fun a => neg_mem a }
  let e : (B →₀ ℤ) ≃ₗ[ℤ] R := LinearEquiv.ofBijective
    (AddMonoidHom.toIntLinearMap (L.toAddMonoidHom.codRestrict R fun f => ⟨f, rfl⟩))
    ⟨fun f g h => Li (congrArg Subtype.val h), fun ⟨x, f, hf⟩ => ⟨f, Subtype.ext hf⟩⟩
  let b : Module.Basis B ℤ R := ⟨e.symm⟩
  have hb : ∀ A, (b A : 𝒜) = β' A := fun A => Ls A
  have hr : ∀ (x : R) f, L f = x → b.repr x = f := fun x f h => e.symm_apply_eq.2 (Subtype.ext h.symm)
  let θ' : R →+* R := θ.restrict R R fun x hx => cl θ.toAddMonoidHom (fun D => by
    show θ (β D.1) ∈ _
    rw [hθ]; exact bm ⟨d D.1, dB _ D.2⟩) x hx
  have hprod : ∀ A C : B, ∃ S : Multiset B, S.map Subtype.val = P A.1 C.1 ∧ b.repr (b A * b C) = cnt S := by
    intro A C
    obtain ⟨S, h1, h2⟩ := hm A C
    refine ⟨S, h1, hr _ _ ?_⟩
    rw [lc_cnt, ← h2]; show _ = (b A : 𝒜) * b C; rw [hb, hb]
  let o' : B := ⟨o, oB⟩
  let p0 : B := ⟨p, pB⟩
  let d' : B → B := fun x => ⟨d x.1, dB _ x.2⟩
  have hpos : ∀ A C E : B, 0 ≤ b.repr (b A * b C) E := fun A C E => by
    obtain ⟨S, -, h⟩ := hprod A C
    rw [h, cnt_apply]; positivity
  let D : Dat R B :=
    { b := b, o := o', bo := Subtype.ext ((hb o').trans ho), pos := hpos, d := d', θ := θ'
      θb := fun A => Subtype.ext (by show θ (b A : 𝒜) = (b (d' A) : 𝒜); rw [hb, hb]; exact hθ _)
      dd := fun A => Subtype.ext (hdd _)
      tr := fun A C => by
        obtain ⟨S, h1, h2⟩ := hprod A C
        have h3 : (S.map Subtype.val).count o'.1 = S.count o' := by
          convert Multiset.count_map_eq_count' _ S Subtype.val_injective o'
        rw [h2, cnt_apply, ← h3, h1, htr]
        by_cases h : C = d' A
        · rw [if_pos h, if_pos (congrArg Subtype.val h)]; norm_num
        · rw [if_neg h, if_neg fun e => h (Subtype.ext e)]; norm_num
      π := b p0
      πp := fun C => by rw [Module.Basis.repr_self, Finsupp.single_apply]; split_ifs <;> norm_num
      gen := fun A => by
        obtain ⟨i, j, S, hA, hS⟩ := A.2
        obtain ⟨S', hS'⟩ := liftM Bp S fun z hz => ⟨i, j, S, hz, hS⟩
        refine ⟨i, j, ?_⟩
        rw [hr _ (cnt S') ?_, cnt_apply]
        · have : A ∈ S' := by
            obtain ⟨A', h', e'⟩ := Multiset.mem_map.1 (hS' ▸ hA : A.1 ∈ S'.map Subtype.val)
            exact Subtype.ext e' ▸ h'
          have h3 : 0 < S'.count A := by convert Multiset.count_pos.2 this
          exact_mod_cast h3
        · rw [lc_cnt]
          show _ = ((b p0 : 𝒜)) ^ i * θ ((b p0 : 𝒜)) ^ j
          rw [hb]
          show _ = β p ^ i * θ (β p) ^ j
          rw [hθ, ← hS, ← hS', Multiset.map_map]; rfl }
  exact ⟨R, B, inferInstance, D, Subtype.val, p0, Subtype.val_injective, rfl, rfl, rfl, fun _ => rfl, hprod⟩
end AutomorphicBasedRingConstruction
end SchurFunctorLifts
end
end
