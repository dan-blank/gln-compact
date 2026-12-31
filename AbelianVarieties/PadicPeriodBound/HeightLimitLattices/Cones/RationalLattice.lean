import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.FamilySystems

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v
open WF ValLat FiniteLengthSystem PP PP.Sub
namespace Gr

section
variable {F : Type} [Field F] {W : LeveledPartitionPartyModel F} {G : Type} [Fintype G]
theorem mem_subobjectDirectSum_iff {U : G → W.M.Sub Unit} {x} : x ∈ (HarderNarasimhan.directSumSub U : W.M.Sub G).1 ↔ ∀ g, (fun _ : Unit => x g) ∈ (U g).1 := by
  have e : (HarderNarasimhan.directSumSub U : W.M.Sub G) = Finset.univ.inf fun j => (U j).comap (sel F fun _ => j) :=
    (Finset.inf_univ_eq_iInf _).symm
  rw [e, coe_finsetInf, Finset.inf_univ_eq_iInf, Submodule.mem_iInf]
  exact forall_congr' fun g => mem_comap_selection_iff
theorem directSum_eq_comap_pi (U : G → W.M.Sub Unit) :
    (HarderNarasimhan.directSumSub U : W.M.Sub G) = (Sub.pi U).comap (sel F (Prod.snd : Unit × G → G)) :=
  Sub.ext fun x => by rw [mem_subobjectDirectSum_iff, mem_comap_selection_iff, Sub.mem_pi]; rfl
theorem subobjectDirectSum_eq_pi_map (U : G → W.M.Sub Unit) :
    (HarderNarasimhan.directSumSub U : W.M.Sub G) = (Sub.pi U).map (sel F fun g : G => ((), g)) := by
  classical
  rw [directSum_eq_comap_pi]
  exact (map_eq_comap (by rw [sel_mul_sel_eq_sel_comp]; exact sel_id_eq_one) (by rw [sel_mul_sel_eq_sel_comp]; exact sel_id_eq_one) _).symm
theorem length_subobjectDirectSum (U : G → W.M.Sub Unit) : lg (HarderNarasimhan.directSumSub U : W.M.Sub G) = ∑ g, lg (U g) := by
  classical
  rw [← length_pi₂, subobjectDirectSum_eq_pi_map]
  refine le_antisymm (length_map_le₆ _ _) ?_
  have := length_map_le₆ (sel F (Prod.snd : Unit × G → G)) ((Sub.pi U).map (sel F fun g : G => ((), g)) : W.M.Sub G)
  rw [Sub.map_map, sel_mul_sel_eq_sel_comp] at this
  have e : sel F ((fun g : G => ((), g)) ∘ (Prod.snd : Unit × G → G)) = 1 := sel_id_eq_one
  rwa [e, Sub.map_one] at this
theorem subobjectDirectSum_top : (HarderNarasimhan.directSumSub (fun _ => ⊤) : W.M.Sub G) = ⊤ := by
  rw [directSum_eq_comap_pi]; exact (congrArg _ pi_top).trans (Sub.comap_top _)
theorem subobjectDirectSum_mono {x y : G → W.M.Sub Unit} (h : ∀ s, x s ≤ y s) : (HarderNarasimhan.directSumSub x : W.M.Sub G) ≤ HarderNarasimhan.directSumSub y := by
  rw [directSum_eq_comap_pi, directSum_eq_comap_pi]; exact Sub.comap_mono _ (pi_mono h)
theorem subobjectDirectSum_inf (x y : G → W.M.Sub Unit) : (HarderNarasimhan.directSumSub fun s => x s ⊓ y s : W.M.Sub G) = HarderNarasimhan.directSumSub x ⊓ HarderNarasimhan.directSumSub y := by
  rw [directSum_eq_comap_pi, directSum_eq_comap_pi, directSum_eq_comap_pi]
  exact (congrArg _ (pi_inf _ _)).trans (Sub.comap_inf _ _ _)
theorem valuedActionMap_apply [Nonempty G] [DecidableEq G] (g) (t : Matrix G G F) (x : Tm W G) (u) :
    (mvV W g t).f x u = ((W.act.hom g).app G (x ())).map (un t) := rfl
end

theorem rational_lattice_laws : ConeLatticeAuxiliaryStatement := fun F _ W σ _ _ _ =>
  { inf := fun g t x y => funext fun _ => by
      obtain ⟨u, hu⟩ := isUnit_invertibleReplacement t
      change ((W.act.hom g).app σ (x () ⊓ y ())).map (un t) =
        ((W.act.hom g).app σ (x ())).map (un t) ⊓ ((W.act.hom g).app σ (y ())).map (un t)
      have e : ∀ S : W.M.Sub σ, S.map u.1 = S.comap u⁻¹.1 := map_eq_comap (by simp) (by simp)
      rw [← hu, e, e, e, Hom.app_inf, Sub.comap_inf]
    one := fun x => funext fun _ => by rw [valuedActionMap_apply, invertibleReplacement_eq_of_isUnit isUnit_one, Sub.map_one, W.act.one]
    mul := fun g g' t t' h h' x => funext fun _ => by
      rw [valuedActionMap_apply, valuedActionMap_apply, valuedActionMap_apply, invertibleReplacement_eq_of_isUnit h, invertibleReplacement_eq_of_isUnit h', invertibleReplacement_eq_of_isUnit (h.mul h'), W.act.mul, Hom.app_map, Sub.map_map]
    ds := ⟨⟨⟨fun x _ => HarderNarasimhan.directSumSub x, fun x y h _ => subobjectDirectSum_mono h⟩,
        fun x => (val_eq_inv_card_mul_length _).trans (congrArg _ (length_subobjectDirectSum x)), funext fun _ => subobjectDirectSum_top⟩,
      fun x y => funext fun _ => subobjectDirectSum_inf x y, fun _ => rfl⟩
    ren := fun g x => by rw [subobjectDirectSum_eq_pi_map, subobjectDirectSum_eq_pi_map, Hom.app_map, Hom.app_pi] }

variable {A : Arith} {dg : Degree A} {σ : Type} [Fintype σ] [DecidableEq σ] {C c a H : ℝ}
theorem deg_map (Ta : TauLaws dg) (HL : HtLaws dg C) (h1 : 1 ≤ H) (hc : Real.log (2 * card σ + 2) ≤ c * H) (ha : 0 ≤ a)
    (t : Matrix σ σ ℤ) (hd : t.det ≠ 0) (ht : ∀ i k, |(t i k : ℝ)| ≤ Real.exp (a * H)) (g) {S : A.M.Sub σ} (hS : A.Word S) :
    IsUnit (intCastMatrix₂ ℚ t) ∧ -dg.deg (((A.act.hom g).app σ S).map (intCastMatrix₂ ℚ t) : A.M.Sub σ) ≤
      -dg.deg S + (c + a + 2 + 60 * C * c) * (H * card σ) ∧
    -dg.deg S ≤ -dg.deg (((A.act.hom g).app σ S).map (intCastMatrix₂ ℚ t) : A.M.Sub σ) + (c + a + 2 + 60 * C * c) * (H * card σ) := by
  have hC : 0 ≤ C := zero_le_one.trans HL.one_le
  have u : IsUnit (intCastMatrix₂ ℚ t) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have := (Int.castRingHom ℚ).map_det t
    exact fun e => hd (by simpa using this.trans e)
  obtain ⟨p, hp⟩ := u.exists_left_inv
  have n0 : (0 : ℝ) ≤ card σ := Nat.cast_nonneg _
  have cH : 0 ≤ c * H := (log_nonneg' _).trans hc
  have aH : 0 ≤ a * H := by positivity
  have lo : ∀ S : A.M.Sub σ, A.Word S → -0 ≤ HeightForForm dg S (euc σ) := fun S h => by
    linarith [(HL.plain S h).1, dg.nonpos _ h]
  have bd : ∀ x, euc σ (re (intCastMatrix₂ ℚ t) *ᵥ x) ≤ Real.exp (2 * (c * H + a * H)) * euc σ x := fun x => by
    refine (euclideanForm_mulVec_le _ (δ := Real.exp (a * H)) (fun k i => by simpa [re, intCastMatrix₂] using ht k i) x).trans
      (mul_le_mul_of_nonneg_right ?_ (euclideanForm_nonneg x))
    have := (Real.log_le_iff_le_exp (by positivity)).1 hc
    have l : (card σ : ℝ) ≤ Real.exp (c * H) := by linarith
    rw [mul_add, Real.exp_add, two_mul (c * H), two_mul (a * H), Real.exp_add, Real.exp_add, ← mul_assoc, _root_.sq]
    gcongr
  have w := Arith.word_act g hS
  have w' : A.Word (((A.act.hom g).app σ S).map (intCastMatrix₂ ℚ t) : A.M.Sub σ) := Arith.word_map _ w
  have a1 := Wa.ht_map Ta HL euclideanForm_posDef (add_nonneg cH aH) lo t bd w
  have a2 := Wa.ht_back Ta HL euclideanForm_posDef (add_nonneg cH aH) lo t p hp bd w
  rw [HL.act g S _ hS] at a1 a2
  have m1 : mu (card σ) ≤ c * (H * card σ) := by
    have := mul_le_mul_of_nonneg_left hc n0
    unfold mu; linarith
  have m4 : ∀ n, n ≤ 4 * card σ → C * mu n ≤ C * (16 * (c * (H * card σ))) := fun n h => mul_le_mul_of_nonneg_left (by
    linarith [mu_mono (show n ≤ 2 * (2 * card σ) by omega), mu_two_mul (2 * card σ), mu_two_mul (card σ)]) hC
  have m1' := mul_le_mul_of_nonneg_left m1 hC
  have t1 : -(card σ : ℝ) ≤ dg.deg (⊤ : A.M.Sub σ) := by
    rw [← subobjectDirectSum_top, Ta.deg_dsum _ fun _ => Arith.word_top]
    have : ∑ _g : σ, (-1 : ℝ) ≤ ∑ _g : σ, dg.deg (⊤ : A.M.Sub Unit) := Finset.sum_le_sum fun g _ =>
      le_trans (by linarith [Real.log_two_lt_d9]) (Ta.deg_step _ A.top_mem_steps)
    simpa using this
  have n1 : (card σ : ℝ) ≤ H * card σ := le_mul_of_one_le_left n0 h1
  have z : 0 ≤ C * (c * (H * card σ)) := (mul_nonneg hC (mu_nonneg _)).trans m1'
  have p1 := HL.plain S hS
  have p2 := HL.plain _ w'
  have p3 := (HL.plain (⊤ : A.M.Sub σ) Arith.word_top).2
  have := m4 (card σ + card σ) (by omega)
  have := m4 (3 * card σ) (by omega)
  exact ⟨u, by linarith [p1.2, p2.1], by linarith [p1.1, p2.2]⟩

end Gr
end HeightLimitLattices
