import GaussianModel.RankTwo.Automorphic.Ideals.Basic
import GaussianModel.Foundations.Hecke.Equidistribution
import GaussianModel.Foundations.Ideles.Main

noncomputable section
namespace Automorphic
open NumberField Finset Filter Topology ComplexConjugate
variable {F : Type} [Field F] [NumberField F] {v : Place F} {ℓ ℓ' P P' : ℝ}

variable (F) in
def primeWindow (ℓ P : ℝ) : Finset (Place F) := {v ∈ primes F (Real.exp (P + ℓ)) | (pnorm v).Prime ∧ Real.log (pnorm v) ∈ Set.Ico P (P + ℓ)}

theorem mem_primeWindow : v ∈ primeWindow F ℓ P ↔ (pnorm v).Prime ∧ P ≤ Real.log (pnorm v) ∧ Real.log (pnorm v) < P + ℓ := by
  rw [primeWindow, mem_filter, mem_primes]; exact and_iff_right_of_imp fun h => Real.le_exp_of_log_le h.2.2.le

theorem weight_pos (v : Place F) : 0 < Real.log (pnorm v) / pnorm v := div_pos (Real.log_pos (mod_cast one_lt_pnorm v)) (pnorm_pos v)

theorem eventually_degOne {p : Place F → Prop} : (∀ᶠ v in degOne F, p v) ↔ ∀ᶠ v in cofinite, (pnorm v).Prime → p v := eventually_inf_principal

theorem degOne_le : degOne F ≤ cofinite := inf_le_left

theorem tendsto_pnorm : Tendsto (fun v : Place F => (pnorm v : ℝ)) cofinite atTop :=
  tendsto_atTop.2 fun X => (primes F X).eventually_cofinite_notMem.mono fun _ h => le_of_not_ge (mt mem_primes.2 h)

theorem eventually_primeWindow {p : Place F → Prop} (h : ∀ᶠ v in degOne F, p v) : ∀ᶠ P in atTop, ∀ ℓ, ∀ v ∈ primeWindow F ℓ P, p v := by
  filter_upwards [(eventually_cofinite.1 (eventually_degOne.1 h)).eventually_all.2 fun v _ => eventually_gt_atTop (Real.log (pnorm v))] with P k ℓ v m
  rw [mem_primeWindow] at m
  exact by_contra fun n => (k v fun i => n (i m.1)).not_ge m.2.1

section Linear
variable {E E' : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E'] {g h : Place F → E}

theorem primeSum_eq (ℓ P) (g : Place F → E) : primeSum ℓ P g = ∑ v ∈ primeWindow F ℓ P, (Real.log (pnorm v) / pnorm v) • g v := rfl

theorem primeSum_congr (e : ∀ v ∈ primeWindow F ℓ P, g v = h v) : primeSum ℓ P g = primeSum ℓ P h := sum_congr rfl fun v m => by rw [e v m]

theorem primeSum_eventuallyEq (e : g =ᶠ[degOne F] h) (ℓ) : (primeSum ℓ · g) =ᶠ[atTop] (primeSum ℓ · h) :=
  (eventually_primeWindow e).mono fun _ k => primeSum_congr (k ℓ)

@[simp] theorem primeSum_zero : primeSum ℓ P (fun _ : Place F => (0 : E)) = 0 := by simp [primeSum_eq]

end Linear

section Order
variable {g h : Place F → ℝ}

theorem primeSum_le (le : ∀ v ∈ primeWindow F ℓ P, g v ≤ h v) : primeSum ℓ P g ≤ primeSum ℓ P h :=
  sum_le_sum fun v m => mul_le_mul_of_nonneg_left (le v m) (weight_pos v).le

@[gcongr] theorem primeSum_mono (le : ∀ v, g v ≤ h v) : primeSum ℓ P g ≤ primeSum ℓ P h := primeSum_le fun v _ => le v

theorem primeSum_nonneg (le : ∀ v, 0 ≤ g v) : 0 ≤ primeSum ℓ P g := primeSum_zero.ge.trans (primeSum_mono le)

end Order

variable (F)

open GaussianFoundations Ideles in
theorem primeSum_one : primeSum ℓ P (fun _ : Place F => (1 : ℝ)) = primeMass {v : DegOne F | Real.log (pnorm v.1) ∈ Set.Ico P (P + ℓ)} := by
  rw [primeMass, ← finsum_mem_image (f := fun v : Place F => Real.log (pnorm v) / pnorm v) Subtype.val_injective.injOn, primeSum_eq, ← finsum_mem_coe_finset]
  exact finsum_mem_congr (by ext; simp [mem_primeWindow]; tauto) (by simp)

open GaussianFoundations Ideles in
theorem primeMass_mono {s t : Set ℝ} (h : s ⊆ t) (b : BddAbove t) :
    primeMass {v : DegOne F | Real.log (pnorm v.1) ∈ s} ≤ primeMass {v : DegOne F | Real.log (pnorm v.1) ∈ t} := by
  obtain ⟨y, b⟩ := b
  have f : {v : DegOne F | Real.log (pnorm v.1) ∈ t}.Finite := (finite_log_le F y).subset fun _ m => b m
  have g : {v : DegOne F | Real.log (pnorm v.1) ∈ s}.Finite := f.subset fun _ m => h m
  rw [primeMass, primeMass, finsum_mem_eq_finite_toFinset_sum _ f, finsum_mem_eq_finite_toFinset_sum _ g]
  exact sum_le_sum_of_subset_of_nonneg (Set.Finite.toFinset_subset_toFinset.2 fun _ m => h m) fun v _ _ => (weight_pos v.1).le

theorem tendsto_primeSum_one (h : 0 ≤ ℓ) : Tendsto (fun P => primeSum ℓ P fun _ : Place F => (1 : ℝ)) atTop (𝓝 ℓ) := by
  refine Metric.tendsto_nhds.2 fun ε p => ?_
  obtain ⟨δ, d, l⟩ := (((by fun_prop : Continuous fun δ : ℝ => δ * (ℓ + δ + 2)).tendsto' 0 0 (by simp)).eventually_lt_const p).exists_gt
  have m := (GaussianFoundations.HeckeCharacters₂.instPrimeFacts F).mertens δ d
  filter_upwards [m, (tendsto_atTop_add_const_right _ (-δ) tendsto_id).eventually m] with P a b
  have u := abs_le.1 (b (P + ℓ) (by dsimp; linarith))
  have v := primeMass_mono F (s := .Ico P (P + ℓ)) (t := .Ioc (P + -δ) (P + ℓ)) (by grind) bddAbove_Ioc
  rw [Real.dist_eq, abs_lt]
  refine ⟨?_, by rw [primeSum_one]; dsimp only [id] at u; nlinarith [u.2]⟩
  obtain k | k := le_total ℓ δ
  · nlinarith [primeSum_nonneg (F := F) (ℓ := ℓ) (P := P) fun _ => zero_le_one]
  have w := primeMass_mono F (s := .Ioc P (P + ℓ - δ)) (t := .Ico P (P + ℓ)) (by grind) bddAbove_Ico
  rw [primeSum_one]; nlinarith [(abs_le.1 (a (P + ℓ - δ) (by linarith))).1]

instance : (degOne F).NeBot := ⟨fun e => by
  obtain ⟨P, a, b⟩ := (((tendsto_primeSum_one F zero_le_one).eventually_ne one_ne_zero).and
    (primeSum_eventuallyEq (F := F) (g := fun _ => (1 : ℝ)) (h := fun _ => 0) (e ▸ eventually_bot) 1)).exists
  exact a (b.trans primeSum_zero)⟩

variable {F}

variable {E H : Type} [Field E] [NumberField E] [Algebra F E] [Field H] [NumberField H] [Algebra F H] [Algebra E H] {w : Place E}

@[simp] theorem below_asIdeal (w : Place E) : (below F w).asIdeal = w.asIdeal.under (𝓞 F) := rfl

@[simp] theorem below_below [IsScalarTower F E H] (w : Place H) : below F (below E w) = below F w := IsDedekindDomain.HeightOneSpectrum.ext (Ideal.under_under _)

@[simp] theorem below_self (v : Place F) : below F v = v := rfl

instance (w : Place E) : w.asIdeal.LiesOver (below F w).asIdeal := ⟨rfl⟩

open Classical in
variable (E) in
def above (v : Place F) : Finset (Place E) := {w ∈ primes E (pnorm v) | below F w = v ∧ pnorm w = pnorm v}

variable {M : Type} [AddCommGroup M] [Module ℝ M]

end Automorphic
