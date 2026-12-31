import GaussianModel.SteinbergRankThree.LineBundles.Isogeny.ThetaFunctions.OddTheta
noncomputable section
namespace SteinbergRankThree.Isogeny
open Module
open scoped UpperHalfPlane
variable {τ : ℍ} {d d' e : ℤ} {c c' b : ℂ} {f g : ℂ → ℂ} {α : Type*} [Fintype α] {y : α → ℂ}

theorem Sec.eq_zero_of_lt_card (h : f ∈ Sec τ d c) (ap : Apart τ y) (hd : d < Fintype.card α) (z : ∀ i, f (y i) = 0) : f = 0 := by
  obtain ⟨g, m, e⟩ := Sec.exists_factors h ap z
  ext; simp [e, Sec.eq_zero_of_neg m (by omega)]

theorem Sec.eq_zero_of_le_card (h : f ∈ Sec τ d c) (ap : Apart τ y) (hd : d ≤ Fintype.card α) (hc : ∑ i, y i + c ∉ periods τ)
    (z : ∀ i, f (y i) = 0) : f = 0 := by
  rcases hd.lt_or_eq with l | rfl
  · exact Sec.eq_zero_of_lt_card h ap l z
  obtain ⟨g, m, e⟩ := Sec.exists_factors h ap z
  ext; simp [e, Sec.eq_zero_of_notMem (Sec.cast m (sub_self _) (add_comm ..)) hc]

open Classical in
def lagrange (τ : ℍ) (c : ℂ) (y : α → ℂ) (i : α) (z : ℂ) : ℂ :=
  sigma τ (z - y i + (∑ j, y j + c)) * (∏ j ∈ {i}ᶜ, sigma τ (z - y j)) / (sigma τ (∑ j, y j + c) * ∏ j ∈ {i}ᶜ, sigma τ (y i - y j))

theorem lagrange_mem (τ : ℍ) (c : ℂ) (y : α → ℂ) (i : α) : lagrange τ c y i ∈ Sec τ (Fintype.card α) c := by
  classical
  refine Sec.cast (Sec.mul (Sec.mul (Sec.shift (sigma_add_mem τ (∑ j, y j + c)) (-y i)) (prod_sigma_mem τ {i}ᶜ y)) (Sec.const _)) ?_ ?_
  · have := Fintype.card_pos_iff.2 ⟨i⟩
    simp [Finset.card_compl]; omega
  · rw [Fintype.sum_eq_add_sum_compl i]; push_cast; ring

theorem lagrange_self (ap : Apart τ y) (hc : ∑ i, y i + c ∉ periods τ) (i : α) : lagrange τ c y i (y i) = 1 := by
  rw [lagrange, sub_self, zero_add]
  exact div_self (mul_ne_zero (sigma_ne_zero hc) (Finset.prod_ne_zero_iff.2 fun j m => sigma_ne_zero (ap (Ne.symm (by simpa using m)))))

theorem lagrange_of_ne {i j : α} (h : i ≠ j) : lagrange τ c y i (y j) = 0 := by
  rw [lagrange, Finset.prod_eq_zero (i := j) (by simpa using h.symm) (by simp)]; simp

theorem Sec.eq_sum_lagrange (h : f ∈ Sec τ d c) (ap : Apart τ y) (hd : Fintype.card α = d) (hc : ∑ i, y i + c ∉ periods τ) (z : ℂ) :
    f z = ∑ i, lagrange τ c y i z * f (y i) := by
  subst hd
  have e := Sec.eq_zero_of_le_card (sub_mem h (Submodule.sum_smul_mem _ (t := .univ) (fun i => f (y i)) fun i _ => lagrange_mem τ c y i))
    ap le_rfl hc fun j => ?_
  · simpa [sub_eq_zero, mul_comm] using congrFun e z
  rw [Pi.sub_apply, Finset.sum_apply, Fintype.sum_eq_single j fun i n => by simp [lagrange_of_ne n]]
  simp [lagrange_self ap hc]

theorem Sec.existsUnique_eval (ap : Apart τ y) (hd : Fintype.card α = d) (hc : ∑ i, y i + c ∉ periods τ) (w : α → ℂ) :
    ∃! f, f ∈ Sec τ d c ∧ ∀ i, f (y i) = w i := by
  refine ⟨∑ i, w i • lagrange τ c y i, ⟨Submodule.sum_smul_mem _ _ fun i _ => hd ▸ lagrange_mem τ c y i, fun j => ?_⟩, fun f h => ?_⟩
  · rw [Finset.sum_apply, Fintype.sum_eq_single j fun i n => by simp [lagrange_of_ne n]]
    simp [lagrange_self ap hc]
  · ext z; simp [Sec.eq_sum_lagrange h.1 ap hd hc z, h.2, mul_comm]

theorem Sec.exists_avoid (τ : ℍ) (hd : 2 ≤ d) (c : ℂ) {s : Set ℂ} (h : s.Countable) : ∃ g ∈ Sec τ d c, ∀ y ∈ s, g y ≠ 0 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = n + 1 := ⟨(d - 1).toNat, by omega⟩
  obtain ⟨t, ht⟩ := exists_notMem_of_countable (h.biUnion fun y _ => (countable_affine (countable_periods τ) one_ne_zero y).union
    (countable_affine (countable_periods τ) (r := -n) (by simp; omega) (y + c)))
  refine ⟨_, Sec.cast (Sec.mul (Sec.pow (sigma_add_mem τ t) n) (sigma_add_mem τ (c - n * t))) (by ring) (by ring), fun y m => ?_⟩
  refine mul_ne_zero (pow_ne_zero _ (sigma_ne_zero fun k => ht (Set.mem_biUnion m (.inl ?_))))
    (sigma_ne_zero fun k => ht (Set.mem_biUnion m (.inr ?_))) <;> change _ ∈ periods τ <;> convert k using 1 <;> ring

theorem Sec.exists_eval (ap : Apart τ y) (hd : Fintype.card α < d) (c : ℂ) (w : α → ℂ) : ∃ f ∈ Sec τ d c, ∀ i, f (y i) = w i := by
  classical
  have k (i) : ∃ f ∈ Sec τ d c, f (y i) ≠ 0 ∧ ∀ j ≠ i, f (y j) = 0 := by
    have := Fintype.card_pos_iff.2 ⟨i⟩
    obtain ⟨g, m, n⟩ := Sec.exists_avoid τ (d := d - ({i}ᶜ : Finset α).card) (by simp [Finset.card_compl]; omega)
      (c + ∑ j ∈ {i}ᶜ, y j) (Set.countable_singleton (y i))
    exact ⟨_, Sec.cast (Sec.mul m (prod_sigma_mem τ {i}ᶜ y)) (by ring) (by ring),
      mul_ne_zero (n _ rfl) (Finset.prod_ne_zero_iff.2 fun j m => sigma_ne_zero (ap (Ne.symm (by simpa using m)))),
      fun j n => mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := j) (by simpa) (by simp))⟩
  choose f m n z using k
  refine ⟨∑ i, (w i / f i (y i)) • f i, Submodule.sum_smul_mem _ _ fun i _ => m i, fun j => ?_⟩
  rw [Finset.sum_apply, Fintype.sum_eq_single j fun i n => by simp [z i j n.symm]]
  simp [n]

def secEval (τ : ℍ) (d : ℤ) (c : ℂ) (y : α → ℂ) : Sec τ d c →ₗ[ℂ] α → ℂ := (LinearMap.funLeft ℂ ℂ y).domRestrict _

instance : FiniteDimensional ℂ (Sec τ d c) := by
  obtain ⟨y, ap, -⟩ := exists_apart τ (Fin (d.toNat + 1)) Set.countable_empty
  exact .of_injective (secEval τ d c y) ((injective_iff_map_eq_zero _).2 fun f z =>
    Subtype.ext (Sec.eq_zero_of_lt_card f.2 ap (by rw [Fintype.card_fin]; omega) (congrFun z)))

theorem sec_eq_bot (hd : d < 0) : Sec τ d c = ⊥ := (Submodule.eq_bot_iff _).2 fun _ h => Sec.eq_zero_of_neg h hd

theorem finrank_sec (hd : 0 < d) : (finrank ℂ (Sec τ d c) : ℤ) = d := by
  lift d to ℕ using hd.le
  have : NeZero d := ⟨by omega⟩
  obtain ⟨y, ap, n, -⟩ := exists_apart_sum τ (Fin d) c Set.countable_empty
  have e := LinearEquiv.ofBijective (secEval τ d c y) ⟨(injective_iff_map_eq_zero _).2 fun f z =>
    Subtype.ext (Sec.eq_zero_of_le_card f.2 ap (by simp) n (congrFun z)), fun w =>
    let ⟨f, h, _⟩ := Sec.existsUnique_eval (d := d) ap (by simp) n w; ⟨⟨f, h.1⟩, funext h.2⟩⟩
  simpa using e.finrank_eq

open Classical in
theorem finrank_sec_eq : finrank ℂ (Sec τ d c) = if d = 0 ∧ c ∈ periods τ then 1 else d.toNat := by
  rcases lt_trichotomy d 0 with l | rfl | l
  · rw [sec_eq_bot l]; simp [l.ne]; omega
  · by_cases m : c ∈ periods τ
    · rw [ite_eq_left ⟨rfl, m⟩]
      exact finrank_eq_one ⟨_, expUnit_mem m⟩ (fun z => expUnit_ne_zero c 0 (congrArg (·.1 0) z))
        fun f => ⟨f.1 0, Subtype.ext (funext fun y => (Sec.eq_expUnit f.2 y).symm)⟩
    · simpa [m, Submodule.eq_bot_iff] using fun f h => Sec.eq_zero_of_notMem h m
  · have := finrank_sec (τ := τ) (c := c) l
    simp [l.ne']; omega

def secBasis₀ (τ : ℍ) (n : ℕ) : Fin n → ℂ → ℂ := fun i =>
  finBasisOfFinrankEq ℂ (Sec τ n 0) (Int.ofNat_inj.1 (finrank_sec (Int.natCast_pos.2 i.pos))) i

def secBasis (τ : ℍ) (n : ℕ) (c : ℂ) (i : Fin n) (y : ℂ) : ℂ := secBasis₀ τ n i (y + c / n)

@[fun_prop] theorem differentiable_secBasis₀ (τ : ℍ) (n : ℕ) (i : Fin n) : Differentiable ℂ (secBasis₀ τ n i) := (mem_sec.1 (Submodule.coe_mem _)).1

theorem secBasis_mem (τ : ℍ) (n : ℕ) (c : ℂ) (i : Fin n) : secBasis τ n c i ∈ Sec τ n c :=
  Sec.cast (Sec.shift (Submodule.coe_mem _) (c / n)) rfl (by simp [mul_div_cancel₀, i.pos.ne'])

theorem secBasis_independent (τ : ℍ) (n : ℕ) (c : ℂ) : LinearIndependent ℂ (secBasis τ n c) := by
  refine Fintype.linearIndependent_iff.2 fun w z i => Fintype.linearIndependent_iff.1
    (finBasisOfFinrankEq ℂ (Sec τ n 0) (Int.ofNat_inj.1 (finrank_sec (Int.natCast_pos.2 i.pos)))).linearIndependent w ?_ i
  ext y; simpa [secBasis, secBasis₀] using congrFun z (y - c / n)

theorem span_secBasis (τ : ℍ) {n : ℕ} (hn : 0 < n) (c : ℂ) : .span ℂ (.range (secBasis τ n c)) = Sec τ n c := by
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (Set.range_subset_iff.2 (secBasis_mem τ n c))) ?_
  simp [finrank_span_eq_card (secBasis_independent τ n c), finrank_sec_eq, hn.ne']
