import AbelianVarieties.PadicPeriodBound.GradedLattices.FamiliesAlongChain

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundGradedLattices
open AbcFoundations HCone HeightLimitLattices
universe u v
namespace Pl
open Scale Gr FiniteLengthSystem Soft
variable {s : Scale} (F : Fn s) {k : s.Amb} {A : Arith} {dg : Degree A} {C C' : ℝ} (M : MorLaws A) (Ln : LenLaws dg C)
  {Λ : Lim dg k} {T : Fm A k}

def Fm.on {X : Seq A k} (h : Adm X) (S : ∀ j, ℕ → A.M.Sub (X j).ι) (w : ∀ᶠ j in (s.U : Filter ℕ), ∀ b, A.Word (S j b)) :
    Fm A k := ⟨fun j b => (X j).on (S j b), _, h.sm, (h.ok.and w).mono fun _ p b => ⟨⟨p.2 b, p.1.pos, p.1.le⟩, le_rfl⟩⟩

theorem chart (H : HtLaws dg C') (hT : IsChainTopToBottom F Λ T) {X : Seq A k} (h : Adm X) (D : ∀ j, Sublattice (A.M.Sub (X j).ι))
    (κ : ℕ → ℝ) (u : ∀ j, ℕ → A.M.Sub (X j).ι) {c K : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K) (w : ∀ j, ∀ S ∈ D j, A.Word S)
    (hD : ∀ᶠ j in (s.U : Filter ℕ), (∀ S ∈ D j, |((X j).on S).len dg (s.r j) - κ j * val S| ≤ K * mu (X j).n ∧
      -(K * er (c * F.η j) (X j).n) ≤ HeightForForm dg S (X j).Q) ∧ ∀ b, HeightForForm dg (u j b) (X j).Q ≤ K * er (c * F.η j) (X j).n)
    (hu : ∀ j, Chn (u j) (F.m j) ∧ ∀ b, u j b ∈ D j)
    (uT : ∀ᶠ j in (s.U : Filter ℕ), ∀ b, Obj.Mor (s.r j) 1 ((X j).on (u j b)) (T.X j b) ∧
      (T.X j b).len dg (s.r j) ≤ κ j * val (u j b) + K * mu (T.N j))
    {x y : ∀ j, A.M.Sub (X j).ι} (hx : ∀ᶠ j in (s.U : Filter ℕ), x j ∈ D j) (hy : ∀ᶠ j in (s.U : Filter ℕ), y j ∈ D j)
    (ex : LeUpToNullSequence s.U (fun j => HeightForForm dg (x j) (X j).Q / (s.r j * s.w j)) fun _ => 0)
    (ey : LeUpToNullSequence s.U (fun j => HeightForForm dg (y j) (X j).Q / (s.r j * s.w j)) fun _ => 0) {a : ℝ} (ax ay)
    (t : Tendsto (fun j => (soft F M Ln).l (Fm.add M (gr M T (h.on (S := x) ax)) (gr M T (h.on (S := y) ay))) j -
      (soft F M Ln).l T.sh j) s.U (𝓝 a)) :
    Tendsto (fun j => κ j / (s.r j * s.w j) * jt (u j) (F.m j) (x j) (y j)) s.U (𝓝 a) := by
  let In : (∀ j, ℕ → A.M.Sub (X j).ι) → Prop := fun S => ∀ᶠ j in (s.U : Filter ℕ), ∀ b, S j b ∈ D j
  let φ : ∀ {S}, In S → Fm A k := fun {S} i => Fm.on h S (i.mono fun j p b => w j _ (p b))
  let ht : (∀ j, ℕ → A.M.Sub (X j).ι) → ℕ → ℝ := fun S => F.sm fun j b => HeightForForm dg (S j b) (X j).Q
  let v : (∀ j, ℕ → A.M.Sub (X j).ι) → ℕ → ℝ := fun S => F.sm fun j b => κ j * val (S j b)
  have z0 : F.sm (fun _ _ => 0) = fun _ => 0 := funext fun _ => by simp [Fn.sm]
  have su : ∀ {S S'}, In S → In S' → In (S ⊔ S') := fun i i' => (i.and i').mono fun j p b => (D j).supClosed (p.1 b) (p.2 b)
  have inf : ∀ {S S'}, In S → In S' → In (S ⊓ S') := fun i i' => (i.and i').mono fun j p b => (D j).infClosed (p.1 b) (p.2 b)
  have e₁ : ∀ {S} (i : In S), LeUpToNullSequence s.U ((soft F M Ln).l (φ i)) (v S) := fun i => F.familySum_le_of_le_add_mu h.sm hK (by
    filter_upwards [i, hD] with j p q b
    exact sub_le_iff_le_add'.1 (abs_le.1 (q.1 _ (p b)).1).2)
  have e₂ : ∀ {S} (i : In S), LeUpToNullSequence s.U (v S) ((soft F M Ln).l (φ i)) := fun i => F.familySum_le_of_le_add_mu h.sm hK (by
    filter_upwards [i, hD] with j p q b
    exact sub_le_iff_le_add'.1 (abs_sub_le_iff.1 (q.1 _ (p b)).1).2)
  have lo : ∀ {S}, In S → LeUpToNullSequence s.U (fun _ => 0) (ht S) := fun i => z0 ▸ F.familySum_le_of_le_add_errorTerm h.sm hc hK (by
    filter_upwards [i, hD] with j p q b
    linarith [(q.1 _ (p b)).2])
  have low : ∀ {S S'} (i : In S) (i' : In S'), LeUpToNullSequence s.U (fun j => (soft F M Ln).l (φ (su i i')) j + (ht (S ⊔ S') j + ht (S ⊓ S') j))
      fun j => (soft F M Ln).l ((soft F M Ln).add (φ i) (φ i')) j + (ht S j + ht S' j) := fun i i' => by
    simp only [ht, soft, ← F.familySum_add₂]
    refine F.familySum_le_of_le_add_mu h.sm (zero_le_one.trans Ln.one_le) ?_
    filter_upwards [i, i', h.ok] with j p q o b
    have := Ln.low (s.r j) o (w j _ (p b)) (w j _ (q b))
    dsimp only [φ, Fm.on, Fm.add, Pi.sup_apply, Pi.inf_apply]; linarith
  have si : ∀ {S S'}, In S → In S' → LeUpToNullSequence s.U (fun j => ht (S ⊔ S') j + ht (S ⊓ S') j) fun j => ht S j + ht S' j := fun i i' => by
    simp only [ht, ← F.familySum_add₂]
    refine F.familySum_le_of_le_add_mu h.sm (zero_le_one.trans H.one_le) ?_
    filter_upwards [i, i', h.ok] with j p q o b
    exact H.sup_inf _ _ _ (w j _ (p b)) (w j _ (q b)) o.pos
  have mo : ∀ {S S'} (i : In S) (i' : In S'), S ≤ S' → (soft F M Ln).R (φ i) (φ i') := fun i i' l =>
    Fm.of₀ M le_rfl (h.ok.mono fun j o b => M.on _ o (l j b))
  let u' : ∀ j, ℕ → A.M.Sub (X j).ι := fun j b => u j (b + 1)
  have iu : In u := .of_forall fun j => (hu j).2
  have iu' : In u' := .of_forall fun j _ => (hu j).2 _
  have r : (soft F M Ln).R (φ iu) T := Fm.of₀ M zero_le_one (uT.mono fun _ p b => (p b).1)
  have r' : (soft F M Ln).R (φ iu') T.sh := Fm.R.sh r
  have lT : LeUpToNullSequence s.U ((soft F M Ln).l T.sh) (v u') := F.familySum_le_of_le_add_mu T.sm hK (uT.mono fun _ p b => (p _).2)
  have hu' : LeUpToNullSequence s.U (ht u') fun _ => 0 := z0 ▸ F.familySum_le_of_le_add_errorTerm h.sm hc hK (hD.mono fun j p b => by simpa using p.2 _)
  have key : ∀ {x : ∀ j, A.M.Sub (X j).ι} (ax), (∀ᶠ j in (s.U : Filter ℕ), x j ∈ D j) →
      LeUpToNullSequence s.U (fun j => HeightForForm dg (x j) (X j).Q / (s.r j * s.w j)) (fun _ => 0) → ∃ i : In ((fun j _ => x j) ⊓ u ⊔ u'),
      (soft F M Ln).le (φ i) (gr M T (h.on (S := x) ax)) ∧ (soft F M Ln).le (gr M T (h.on (S := x) ax)) (φ i) ∧
      LeUpToNullSequence s.U (ht ((fun j _ => x j) ⊓ u ⊔ u')) fun _ => 0 := fun {x} ax hx ex => by
    have ix : In fun j _ => x j := hx.mono fun _ p _ => p
    have ia := inf ix iu
    have ia' := inf ix iu'
    have e : (fun j _ => x j) ⊓ u ⊓ u' = (fun j _ => x j) ⊓ u' := by
      rw [inf_assoc, inf_eq_right.2 (show u' ≤ u from fun j b => (hu j).1.1 b.le_succ)]
    have th : LeUpToNullSequence s.U (ht ((fun j _ => x j) ⊓ u)) (ht ((fun j _ => x j) ⊓ u')) := ex.ev (h.ok.mono fun j o => by
      refine (F.normalizedSum_telescope (fun j b => HeightForForm dg (x j ⊓ u j b) (X j).Q) j).le.trans ?_
      rw [(hu j).1.2.1, (hu j).1.2.2, inf_top_eq, inf_bot_eq, H.bot _ o.pos, zero_div])
    have l := low ia iu'
    have l' := si ia iu'
    rw [e] at l l'
    have tv : ∀ j, v ((fun j _ => x j) ⊓ u ⊔ u') j + v ((fun j _ => x j) ⊓ u') j = v ((fun j _ => x j) ⊓ u) j + v u' j := fun j => by
      rw [← e]
      simp only [v, ← F.familySum_add₂, ← mul_add, Pi.sup_apply, Pi.inf_apply, ValLat.modular]
    have t := tel F M Ln (Λ := Λ) (φ ia)
    have c₁ : (fun j => (φ ia).X j 0) = fun j => (X j).on (x j) := funext fun j => by
      change (X j).on (x j ⊓ u j 0) = _
      rw [(hu j).1.2.1, inf_top_eq]
    have c₂ : val (Λ.cls fun j => (φ ia).X j (F.m j)) = 0 := (Λ.val_cls _ ((φ ia).adm F.m)).unique
      (s.to_zero.congr (h.ok.mono fun j o => by
        change _ = HeightForForm dg (x j ⊓ u j _) ((X j).Q + Real.exp (2 * s.r j) • normSqForm (X j).a) - HeightForForm dg (x j ⊓ u j _) (X j).Q
        rw [(hu j).1.2.2, inf_bot_eq, H.bot _ o.pos, H.bot _ (posDef_add o.pos fun x =>
          mul_nonneg (Real.exp_pos _).le (euclideanForm_nonneg _)), sub_zero]))
    rw [c₁, c₂, sub_zero] at t
    have t₂ : LeUpToNullSequence s.U _ (fun j => (soft F M Ln).l (φ ia) j - (soft F M Ln).l (φ ia') j) := (le_of_to t).2
    have a : (soft F M Ln).le (φ (su ia iu')) ((soft F M Ln).add (φ ia) (φ iu')) :=
      (of_R ((soft F M Ln).sup (mo ia (su ia iu') le_sup_left) (mo iu' (su ia iu') le_sup_right))).rev (((l.add th).add hu').add (lo (su ia iu'))).lin
    have b : (soft F M Ln).le (φ (su ia iu')) (gr M T (h.on (S := x) ax)) := a.trans (of_R ((soft F M Ln).sup
      ((soft F M Ln).trans ((soft F M Ln).inf (x := Fm.cst (h.on (S := x) ax)) (mo ia ix inf_le_left) ((soft F M Ln).trans (mo ia iu inf_le_right) r)) ((soft F M Ln).inl _ _))
      ((soft F M Ln).trans r' ((soft F M Ln).inr _ _))))
    exact ⟨su ia iu', b, b.rev (((((((le_of_to (gr_len F M Ln hT (h.on (S := x) ax))).1.add t₂).add lT).add (e₁ ia)).add
      (e₂ ia')).add (e₂ (su ia iu'))).lin fun j => by linarith [tv j]), ((l'.add th).add hu').lin⟩
  obtain ⟨i, a₁, a₂, a₃⟩ := key ax hx ex
  obtain ⟨i', b₁, b₂, b₃⟩ := key ay hy ey
  obtain ⟨t₁, t₂⟩ := le_of_to t
  have g₁ := ((a₁.left _).sup (b₁.right _)).len
  have g₂ := ((a₂.trans (of_R (mo i (su i i') le_sup_left))).sup (b₂.trans (of_R (mo i' (su i i') le_sup_right)))).len
  have ej : ∀ j, κ j / (s.r j * s.w j) * jt (u j) (F.m j) (x j) (y j) =
      v (((fun j _ => x j) ⊓ u ⊔ u') ⊔ ((fun j _ => y j) ⊓ u ⊔ u')) j - v u' j := fun j => by
    rw [← sup_sup_distrib_right]
    simp only [v, Fn.sm, jt, ← sub_div, ← Finset.sum_sub_distrib, ← mul_sub, ← Finset.mul_sum, div_mul_eq_mul_div]
    rfl
  simp only [ej]
  change LeUpToNullSequence s.U (fun j => (soft F M Ln).l ((soft F M Ln).add _ _) j - _) _ at t₁
  change LeUpToNullSequence s.U _ (fun j => (soft F M Ln).l ((soft F M Ln).add _ _) j - _) at t₂
  exact to_of_le ((((((((t₁.add g₁).add (low i i')).add a₃).add b₃).add (lo (su i i'))).add (lo (inf i i'))).add
    (e₂ (su i i'))).add lT).lin ((((t₂.add g₂).add (e₁ (su i i'))).add ((soft F M Ln).mono r')).add (e₂ iu')).lin

variable (M' : MapLaws A) {t t' : AmbientOperator k k} {c : ℝ} (hc : 0 ≤ c)
include M' hc
theorem map_R (ht : ∀ᶠ j in (s.U : Filter ℕ), Bd (c * F.η j) (t j)) {x y : Fm A k} :
    Fm.R F x y → Fm.R F (x.map M t) (y.map M t)
  | ⟨d, hd, m⟩ => Fm.of M (add_nonneg hd hc) zero_le_one (by
    filter_upwards [m, ht, x.ok, y.ok] with j p q u v b _ _
    rw [add_mul]; exact M'.map (u b).1 (v b).1 (F.nn hc j) q (p b))
theorem map_add (ht : ∀ᶠ j in (s.U : Filter ℕ), Bd (c * F.η j) (t j)) (x y : Fm A k) :
    Fm.R F ((x.add M y).map M t) ((x.map M t).add M (y.map M t)) :=
  Fm.of M (add_nonneg hc hc) (d := 4) (by norm_num) (by
    filter_upwards [ht, x.ok, y.ok] with j q u v b o o'
    exact M.mono o (by linarith) (M'.gc₂ (M.ok_add (u b).1 (v b).1) o' (F.nn hc j) q (M.sup (M.admissible_comap _ _ o')
      (M'.gc₁ (u b).1 zero_le_one (F.nn hc j) q (M.inl _ (M.ok_map _ (u b).1)))
      (M'.gc₁ (v b).1 zero_le_one (F.nn hc j) q (M.inr _ (M.ok_map _ (v b).1))))))
end Pl

end PeriodBoundGradedLattices
