import GaussianModel.AllRanks.ModeratePlaces.StableMultiplicities
import GaussianModel.FormsAsCovers.ShtukaSquare.Skoda.Lengths

noncomputable section
namespace FormsAsCovers.Blur.Skoda
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Place Grand.Volume Filter Topology MulOpposite
open Grand.Variety hiding Ambient
open scoped Pointwise

variable {K F L I α : Type} [OpField K] [OpField F] [Consts K F] [CField L] {𝒰 : Ultrafilter I} {b : L} {P R : α} {r : ℝ}

variable (L α) in
structure Window extends Grand.Place.Stage L where
  Γ : α → K
  idem (P : α) : Γ P * Γ P = Γ P
  fixed {g : 𝔖} : g • frame = frame → ∀ P, g • Γ P = Γ P

def Window.Excess (S : Window L α) (b : L) (P R : α) (r : ℝ) : Prop := ∀ g : 𝔖, g • b ⫫ S.frame → ∃ y, S.Rel (g • b) (S.Γ P) y ∧ ‖(1 - S.Γ R) * y‖ = r

theorem Window.Excess.of {S : Window L α} {g : 𝔖} {y} (p : g • b ⫫ S.frame) (h : S.Rel (g • b) (S.Γ P) y) (n : ‖(1 - S.Γ R) * y‖ = r) : S.Excess b P R r := fun g' q => by
  obtain ⟨k, e, i⟩ := p.exists_glue (g := g' * g⁻¹) (h := 1) (by simpa [mul_smul])
  rw [one_smul] at i
  exact ⟨k • y, by simpa [e, mul_smul, S.fixed i] using S.smul i h, by rw [← n, ← rank_smul k (_ * y)]; simp [smul_sub, S.fixed i]⟩

theorem Window.Excess.of_smul {S : Window L α} {g : 𝔖} (h : S.Excess (g • b) P R r) : S.Excess b P R r := fun k => by
  simpa only [mul_smul, inv_smul_smul] using h (k * g⁻¹)

variable [Countable I] [GaussianFoundations.Unbounded (𝒰 : Filter I)] [Countable α]

theorem exists_stage {κ : I → ℕ} (j : InPower K F L 𝒰) {X : α → Submodule (UltraPower K 𝒰)ᵐᵒᵖ (Variety.Ambient K F 𝒰 κ)} {H} (fg : ∀ P, (X P).FG)
    (le : ∀ P, X P ≤ X H) (one : Rk (X H) ⊥ = 1) : ∃ S : Window L α, (∀ P, .ofReal ‖S.Γ P‖ = Rk (X P) ⊥) ∧
      ∃ V : Set Site, V.Countable ∧ ∀ b c, UltraPower.mk 𝒰 c = j.hom b → Lies Vᶜ c → ∀ P Y, (∀ η, η ∈ Y ↔ ∃ ξ ∈ X P, UltraPower.mk 𝒰 c • ξ = η) → Y ≤ X H →
        ∀ R, S.Excess b P R (Rk Y (X R)).toReal := by
  obtain ⟨ξ, e⟩ := exists_eq_span (fg H) Variety.Ambient.saturated_bot one.le
  let T : UltraPower K 𝒰 →ₗ[(UltraPower K 𝒰)ᵐᵒᵖ] Variety.Ambient K F 𝒰 κ := ⟨⟨(op · • ξ), by simp [add_smul]⟩, by simp [mul_smul]⟩
  have hT (x) : T x = op x • ξ := rfl
  have right (x y) : T (x * y) = op y • T x := by simp [hT, mul_smul]
  have inj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun x z => by
    simpa [← e, one, rkOf] using Bezout.Rk_span_le (Y := ⊥) (show op x • ξ ∈ ⊥ from z)
  have (P : α) : ∃ p : UltraPower K 𝒰, p * p = p ∧ (img p).map T = X P := by
    have k : ((X P).comap T).map T = X P := Submodule.map_comap_eq_self fun x n => (Submodule.mem_span_singleton.1 (e ▸ le P n)).elim fun a e => ⟨a.unop, e⟩
    obtain ⟨p, i, e⟩ := saturated_iff_img.1 (saturated_iff_fg.2 (Submodule.fg_of_fg_map_injective T inj (k.symm ▸ fg P)))
    exact ⟨p, i, e ▸ k⟩
  choose Γ idem eq using this
  have mem {p η} : η ∈ (img p).map T ↔ ∃ x, T (p * x) = η :=
    ⟨fun ⟨_, a, e⟩ => let ⟨x, k⟩ := mem_img.1 a; ⟨x, k ▸ e⟩, fun ⟨_, e⟩ => ⟨_, mem_img.2 (dvd_mul_right ..), e⟩⟩
  obtain ⟨z, rfl⟩ := Variety.Ambient.mk_surjective K 𝒰 κ ξ
  let c (i) := cut K F (κ i)
  have null {w} : c * w ∈ nulls K F 𝒰 κ ↔ Variety.Ambient.mk K 𝒰 κ w = 0 := Variety.Ambient.mk_eq_zero.symm
  obtain ⟨f, l⟩ := exists_frame (c * z, Γ)
  let A : Grand.Place.Free K F 𝒰 κ := ⟨c * z, f, l.of fun _ => congrArg Prod.fst, fun i => by
      grw [Pi.mul_apply, rank_mul_le_left]; simpa [c] using mul_norm_cut_le (K := K) (n := κ i) (1 : F),
    fun {x} => by rw [mul_assoc, null, ← map_eq_zero_iff T inj, hT, Variety.Ambient.op_smul]; rfl⟩
  refine ⟨⟨A.stage j, Γ, idem, fun e P => congrArg (·.2 P) (fixed_of_frame l e)⟩, fun P => ?_, _,
    (Set.countable_range f).preimage GaussianFoundations.TestsBoundedBy.even.injective, fun b w e lies P Y image inside R => ?_⟩
  · rw [← eq P, ← Submodule.map_bot T, Rk.map_eq inj, Rk_img]; rfl
  let J := GaussianFoundations.TestsBoundedBy.even
  obtain ⟨k, q⟩ := exists_move_eq J w
  have away : k • w ⫫ f := q ▸ apart_frame_iff.2 ((lies_move J lies).mono (Set.image_preimage_subset J (Set.range f)ᶜ))
  have rep : UltraPower.mk 𝒰 (k • w) = j.hom (k • b) := by simp only [mk_copy, e, map_smul]
  have term (i) : (k • w) i = ev (w i) := q ▸ map_move J (fun w : I → F => w i) (fun _ _ => rfl) _
  simp only [← eq, mem] at image
  obtain ⟨y, -, h⟩ := (eq H).ge (inside ((image _).2 ⟨T (Γ P), ⟨1, by simp⟩, rfl⟩))
  refine .of (g := k) (y := y) (away.of fun g f => j.hom.injective (by rw [map_smul _ g, ← rep, ← mk_copy, f])) ?_ ?_
  · obtain ⟨x', ex⟩ := UltraPower.mk_surjective 𝒰 (Γ P)
    obtain ⟨y', ey⟩ := UltraPower.mk_surjective 𝒰 y
    rw [hT, hT, ← ex, ← ey, Variety.Ambient.op_smul, Variety.Ambient.op_smul, Variety.Ambient.mk_smul, eq_comm, ← sub_eq_zero, ← map_sub, ← null] at h
    refine ⟨_, x', y', away, rep, ex, ey, ?_⟩
    convert h using 1
    ext i
    simp only [A, Pi.mul_apply, Pi.sub_apply, term, Grand.Place.coeff_apply, mul_sub, mul_assoc, c, fun s t u : F => (commute_evenEmbedding_oddEmbedding s t).left_comm u]
  obtain ⟨p, p₁, p₂, ⟨x, x', s⟩, n⟩ := exists_sum_image (idem R) y
  have u : img (Γ R) ⊔ img y = img p := le_antisymm (sup_le (fun _ m => mem_img.2 (p₁.trans (mem_img.1 m))) fun _ m => mem_img.2 (p₂.trans (mem_img.1 m))) fun _ m => by
    obtain ⟨a, rfl⟩ := mem_img.1 m
    rw [s, add_mul]; exact Submodule.add_mem_sup (mem_img.2 (by simp [mul_assoc])) (mem_img.2 (by simp [mul_assoc]))
  have sum := Rk.sup_left (img (Γ R)) (img y) ⊥
  rw [u, Rk_img, Rk_img, sup_bot_eq] at sum
  replace sum := (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 ((ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)).symm.trans ((congrArg _ n.symm).trans sum))
  rw [show Y = (img y).map T from Submodule.ext fun η => by simp only [image, mem, exists_exists_eq_and, right, h, smul_comm], ← eq R, Rk.map_eq inj, ← sum]
  exact (ENNReal.toReal_ofReal (norm_nonneg _)).symm

variable {𝓒 : Counter K F 𝒰} {B M N W : I → Finset F} {κ : I → ℝ} {k : I → ℕ} {w Λ : ℝ}

theorem exists_unit (o : 1 ≤ B) (r : Reads K 𝒰 𝓒.tail B κ 1) (z : 𝓒.HasMult 1 0) (h : 𝓒.HasMult W w) (p : 0 < w) : ∃ k : I → ℕ,
    ∀ {N}, Reads K 𝒰 𝓒.tail B κ N → 𝓒.StableHullLe N W → (space K 𝒰 k (N * B)).FG ∧ Rk (space K 𝒰 k (N * B)) ⊥ = .ofReal (𝓒.dim N / w) := by
  have t : Tendsto (fun i => w * κ i) 𝒰 atTop := tendsto_atTop.2 fun b => by
    have e : 𝓒.tail 1 w = 0 := by simpa [p.le, p.ne'] using z w p
    filter_upwards [(e ▸ r.tendsto p).eventually_lt_const (u := (max b 1)⁻¹) (by simp)] with i l
    exact not_lt.1 fun h => l.not_ge ((inv_le_tail (by simpa using o i) le_sup_right).trans (Variety.excess_mono (h.le.trans le_sup_left) le_rfl le_rfl))
  refine ⟨fun i => ⌈w * κ i⌉₊, fun {N} r le => ?_⟩
  have lim {Λ} (q₁ : 1 < Λ) : Tendsto (fun i => Λ * tail K (⌈w * κ i⌉₊ * Λ) (N i * B i)) 𝒰 (𝓝 (𝓒.dim N / w)) := by
    have q := one_pos.trans q₁
    have u := r.tendsto (mul_pos q p)
    rw [h.dim_eq le (lt_mul_left p q₁), mul_right_comm, mul_div_cancel_right₀ _ p.ne']
    refine .const_mul _ (tendsto_of_tendsto_of_tendsto_of_le_of_le (div_one (𝓒.tail N _) ▸ u.div (tendsto_nat_ceil_div_atTop.comp t) one_ne_zero) u
      (fun i => ?_) fun i => Variety.excess_mono (by grw [← Nat.le_ceil]; linarith) le_rfl le_rfl)
    have := r.pos i
    have l : 1 ≤ ⌈w * κ i⌉₊ / (w * κ i) := (one_le_div (by positivity)).2 (Nat.le_ceil _)
    refine (div_le_iff₀' (one_pos.trans_le l)).2 ((Variety.excess_le_mul l).trans_eq ?_)
    dsimp only [tail]; congr 2; field_simp
  have d : DimLe K 𝒰 (⌈w * κ ·⌉₊) (fun i => ((N * B) i : Set F)) (fun _ => ∅) (𝓒.dim N / w) := fun Λ q ε e =>
    ((lim (lt_add_of_pos_left 1 q)).eventually_le_const (lt_add_of_pos_right _ e)).mono fun i l => by
      grw [← l, Variety.excess_le_mul ((one_le_div q).2 (lt_add_one Λ).le), ← mul_assoc, mul_div_cancel₀ _ q.ne', tail]
      apply le_of_eq; congr 2; field_simp
  have z := Variety.Ambient.of_empty (K := K) (F := F) (U := 𝒰) (κ := (⌈w * κ ·⌉₊))
  refine ⟨Variety.Ambient.fg_of (fun _ => Finset.finite_toSet _) d, (z ▸ Variety.Ambient.Rk_of_le d).antisymm (le_of_forall_gt_imp_ge_of_dense fun s l => ?_)⟩
  induction s using ENNReal.recTopCoe with
  | top => simp
  | coe s =>
    have := Variety.Ambient.dimLe_of_Rk (B := fun _ => ∅) (fun i => Nat.ceil_pos.2 (mul_pos p (r.pos i))) (fun _ => Finset.finite_toSet _) (by simp) d s.coe_nonneg
      (by simpa only [z, ENNReal.ofReal_coe_nnreal] using l.le)
    simpa using le_of_forall_pos_le_add fun ε e => le_of_tendsto (lim one_lt_two) (this _ two_pos ε e)

end FormsAsCovers.Blur.Skoda
