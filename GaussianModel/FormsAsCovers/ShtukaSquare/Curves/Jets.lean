import GaussianModel.FormsAsCovers.ShtukaSquare.Curves.Lengths
import GaussianModel.FormsAsCovers.ShtukaSquare.Curves.Volumes
noncomputable section
namespace FormsAsCovers.Blur.Curves
open Grand GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms Set Filter Topology MeasureTheory
open Maass (Profile)
variable {E : Type} [VField E] {η ε δ δ' M M' : ℝ} {a e p z Λ : E} {N N' X Y Z : (lin E).Sub Unit} {S T : Set Site} {γ : Type*} [MulAction 𝔖 γ]

theorem indep_of_apart (h : X ⫫ Y) : Indep X Y := by
  obtain ⟨S, a, b⟩ := h
  exact ⟨S, on_iff_lies.2 a, on_iff_lies.2 b⟩

theorem on_mono (h : On S X) (l : S ⊆ T) : On T X := on_iff_lies.2 ((on_iff_lies.1 h).mono l)

theorem lies_mul (h : Lies S a) (k : Lies S p) : Lies S (a * p) :=
  (lies_prod.2 ⟨h, k⟩).of fun g e => by rw [smul_mul']; exact congrArg (fun x : E × E => x.1 * x.2) e

theorem exists_proj (c : T.Countable) (o : On Tᶜ X) : ∃ e, IsProj e ∧ ran e = X ∧ Lies Tᶜ e := by
  obtain ⟨e, h, i, r⟩ := exists_int_idem X
  obtain ⟨g, f, l⟩ := (on_iff_lies.1 o).exists_copy c (Nominal.lies e)
  exact ⟨g • e, ⟨int_smul g h, by rw [← smul_mul', i]⟩, by rw [← smul_ran, r, f], l⟩

theorem ran_mul_le_of_apart (o : Y ⫫ p) (l : ran a ≤ Y) : ran (p * a) ≤ Y := by
  obtain ⟨e, ⟨-, i, rfl⟩, k⟩ := exists_int_idem_apart o
  rw [ran_le_idem i] at l ⊢
  rw [← mul_assoc, k.commute.eq, mul_assoc, l]

theorem IsProj.quot (h : IsProj e) (k : ProjAlong X p) (l : X ≤ ran e) : IsProj (p * e) ∧ ‖p * e‖ = ‖e‖ - rk X := by
  have a := (ran_le_idem h.idem).1 (k.ker.le.trans l)
  refine ⟨⟨v_mul_nonneg k.int h.int, ?_⟩, by rw [k.rank_mul, exc, sup_eq_left.2 l, rk_ran]⟩
  rw [show p * e * (p * e) = p * (e * e) - p * (e * (1 - p)) * e by noncomm_ring, a, h.idem, mul_sub, k.idem]; simp

theorem length_smul (g : 𝔖) : length η (perm g X) (g • a) = length η X a := by simp [length]

variable [P : Fact (0 < η)]

theorem length_sup (h : ProjAlong X p) (o : Y ⫫ p) (a : E) : length η (X ⊔ Y) a = length η Y (p * a) := by
  obtain ⟨q, k, o⟩ := exists_projAlong_apart o
  rw [sup_comm, length_eq (k.mul h o.commute), length_eq k, mul_assoc]

theorem Inside.length_le (h : Inside η ε X Y) (x : X ⫫ Z) (y : Y ⫫ Z) (l : IsLattice Z Λ) : length η Y Λ ≤ length η X Λ + ε * rk Z := by
  obtain ⟨z, ⟨iz, i, rfl⟩, o⟩ := exists_int_idem_apart (x.prod y).symm
  obtain ⟨p, hp, op⟩ := exists_projAlong_apart (apart_prod.1 o).1.symm
  obtain ⟨q, hq, oq⟩ := exists_projAlong_apart (apart_prod.1 o).2.symm
  have k := h (1 - p) ⟨Valued.Basic.int_one_sub hp.int, hp.ker.le⟩
  have c : z ⫫ q * (1 - p) := by apart
  rw [length_eq hq] at k ⊢
  rw [length_eq hp, show q * Λ = q * (p * Λ) + z * (q * (1 - p)) * Λ by rw [c.commute.eq, mul_assoc _ z, (ran_le_idem i).1 l.le]; noncomm_ring]
  grw [size_add_le, size_mul_le_right hq.int, size_mul_le_left l.int (z * _), IsProj.size_mul ⟨iz, i⟩ c, k, rk_ran, mul_comm]

variable {n : ℕ} [NeZero n] {α α' : Profile (FarGroup n)} {W : ℝ} {B B' : Set (V n)}

namespace Jets
variable (J : Jets E α W) (J' : Jets E α' W)

theorem width_pos (J : Jets E α W) : 0 < W := by linarith [J.pos, J.wide]
theorem unit_pos : 0 < J.unit := mul_pos J.frame.unit_pos J.pos
theorem K_le (a) : J.K a ≤ J.N := J.frame.K_le _
theorem rk_N : rk J.N = J.frame.unit * W := by simp [N, J.frame.rk_K, J.width, J.width_pos.le]
theorem N_pos : 0 < rk J.N := J.rk_N ▸ mul_pos J.frame.unit_pos J.width_pos
theorem rk_K (a) : rk (J.K a) = rk J.N - J.unit := by
  rw [K, J.frame.rk_K_of_le (by simp [J.width]; linarith [J.pos, J.wide]), rk_N, J.width, unit]; simp [mul_sub]
theorem on_N : On J.frame.sites J.N := J.frame.on_K _
theorem on_K (a) : On J.frame.sites (J.K a) := J.frame.on_K _
theorem lies_K : Lies J.frame.sites J.K := (lies_iff J.frame.countable).2 fun _ h => funext fun a => (on_iff_lies.1 (J.on_K a)).fixed h
@[fun_prop] theorem continuous_K : Continuous J.K := ((J.frame.continuous_K α 1).comp shift.continuous).congr fun _ => by simp [K]

omit P in
@[fun_prop] theorem continuous_share (Λ) : Continuous (J.share η Λ) := (((continuous_lenQuot_left η Λ).comp J.continuous_K).div_const _).div_const _
omit P in
theorem continuous_share₂ (Λ) : Continuous fun p : V n × V n => J.share₂ J' η Λ p.1 p.2 :=
  (((continuous_lenQuot_left η Λ).comp (J.continuous_K.fst'.sup J'.continuous_K.snd')).div_const _).div_const _
theorem share_nonneg (Λ a) : 0 ≤ J.share η Λ a := div_nonneg length_nonneg J.unit_pos.le
theorem excess_inf_eq_unit_mul_rk (o : On J.frame.sitesᶜ Z) (a) : exc (J.N ⊓ Z) (J.K a) = J.unit * rk Z := by
  have := rk_sup_add_inf (J.N ⊓ Z) (J.K a)
  rw [inf_right_comm, inf_eq_right.2 (J.K_le a), Indep.rk_inf ⟨_, J.on_N, o⟩, Indep.rk_inf ⟨_, J.on_K a, o⟩] at this
  rw [exc]; linear_combination this - rk Z * J.rk_K a

theorem share_le (o : On J.frame.sitesᶜ Z) (l : ran Λ ≤ J.N ⊓ Z) (a) : J.share η Λ a ≤ rk Z :=
  (div_le_iff₀' J.unit_pos).2 (length_le.trans ((excess_mono₃ l le_rfl).trans (J.excess_inf_eq_unit_mul_rk o a).le))

theorem exists_value (c : T.Countable) (d : Disjoint J.frame.sites T) (o : On (J.frame.sites ∪ T)ᶜ Z) (o' : On T N') (l : IsLattice (J.N ⊓ N' ⊓ Z) Λ) (a) :
    ∃ Z' Λ', On Tᶜ Z' ∧ rk Z' = J.unit * rk Z ∧ IsLattice (N' ⊓ Z') Λ' ∧ ∀ Y, On T Y → length η Y Λ' = length η (J.K a ⊔ Y) Λ := by
  obtain ⟨e, he, r, le⟩ := exists_proj c (on_mono (J.on_K a) d.subset_compl_right)
  obtain ⟨m, hm, s, lm⟩ := exists_proj (X := J.N ⊓ Z) c (Class.inf (On Tᶜ) (on_mono J.on_N d.subset_compl_right) (on_mono o (by simp)))
  have h := r ▸ projAlong_one_sub he.int he.idem
  have lp : Lies Tᶜ (1 - e) := le.of fun g f => by simp [smul_sub, f]
  refine ⟨ran ((1 - e) * m), (1 - e) * Λ, on_ran (lies_mul lp lm), ?_, ⟨v_mul_nonneg h.int l.int, le_inf ?_ ?_⟩,
    fun Y y => (length_sup h ⟨_, on_iff_lies.1 y, lp⟩ Λ).symm⟩
  · rw [rk_ran, h.rank_mul, s, J.excess_inf_eq_unit_mul_rk (on_mono o (by simp))]
  · exact ran_mul_le_of_apart ⟨_, on_iff_lies.1 o', lp⟩ (l.le.trans (inf_le_left.trans inf_le_right))
  exact ran_le_ran.2 (mul_dvd_mul_left _ (ran_le_ran.1 (s ▸ l.le.trans (inf_le_inf_right _ inf_le_left))))

variable (η δ M B) in
def Full : Prop := ∀ Z Λ, On J.frame.sitesᶜ Z → IsLattice (J.N ⊓ Z) Λ → TranslateVolumeLe B M {a | J.share η Λ a < size η Λ / rk J.N - δ * rk Z}

variable {J J'}

omit P in
theorem Full.mono (h : J.Full η δ M B) (b : B' ⊆ B) (l : M ≤ M') : J.Full η δ M' B' := fun Z Λ o k => (h Z Λ o k).mono b l le_rfl

theorem Full.second (h : J'.Full η δ M B) (d : Disjoint J.frame.sites J'.frame.sites) (o : On (J.frame.sites ∪ J'.frame.sites)ᶜ Z)
    (l : IsLattice (J.N ⊓ J'.N ⊓ Z) Λ) (a) : TranslateVolumeLe B M {b | J.share₂ J' η Λ a b < J.share η Λ a / rk J'.N - δ * rk Z} := by
  obtain ⟨Z', Λ', o', r, l', e⟩ := J.exists_value (η := η) J'.frame.countable d o J'.on_N l a
  refine (h Z' Λ' o' l').sub fun b k => ?_
  have := J.unit_pos
  simp only [mem_ofPred, share, size, e _ (J'.on_K b), e ⊥ (Class.bot _), sup_bot_eq, r, share₂] at k ⊢
  convert mul_lt_mul_of_pos_left k this using 1 <;> field_simp

end Jets
end FormsAsCovers.Blur.Curves
