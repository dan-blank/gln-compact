import GaussianModel.Arakelov.Digits.ReesPolynomialCount
import GaussianModel.Arakelov.Digits.LineBundleJets

noncomputable section
namespace Arakelov.Digit
open Finset Filter Topology Matrix RamanujanBound RamanujanBound.Variety
open Fintype (card)
variable {d D E N : ℕ} {L : ℝ}

def Lead (d D N : ℕ) (L : ℝ) (f : ℕ → ℝ) : Prop := ∃ P : Polynomial ℝ, P.natDegree ≤ D ∧ P.eval 0 = L ∧ ∀ t ∈ Icc 1 N, f t = t ^ d * P.eval (t : ℝ)

theorem Lead.slope {F : ℕ → ℤ → ℝ} {L : ℕ → ℝ} (s : ℤ) (h : ∀ j ∈ range (E + 1), Lead d D N (L j) (F · j))
    (poly : ∀ t ∈ Icc 1 N, IsPoly E ((s * t).natAbs + E) fun j => F t (min 0 (s * t) + j)) : Lead d (D + E) N (L 0) fun t => F t (s * t) := by
  choose! P deg zero eq using h
  have inj := (Nat.cast_injective (R := ℝ)).injOn (s := range (E + 1))
  refine ⟨∑ j ∈ range (E + 1), P j * (Lagrange.basis (range (E + 1)) (↑) j).comp (.C (s : ℝ) * .X), Polynomial.natDegree_sum_le_of_forall_le _ _ fun j m =>
    Polynomial.natDegree_mul_le_of_le (deg j m) (Polynomial.natDegree_comp_le.trans ?_), ?_, fun t m => ?_⟩
  · simpa [Lagrange.natDegree_basis inj m] using Nat.mul_le_mul_left E (show (.C (s : ℝ) * .X : Polynomial ℝ).natDegree ≤ 1 by compute_degree)
  · simpa +contextual [Polynomial.eval_finsetSum, zero, -mem_range] using Lagrange.eval_interpolate_at_node L inj (i := 0) (by simp)
  obtain ⟨Q, lt, val⟩ := poly t m
  obtain ⟨Q, lt, val⟩ : ∃ Q : Polynomial ℝ, Q.degree < (E + 1 : ℕ) ∧ ∀ j : ℤ, j = s * t ∨ 0 ≤ j ∧ j ≤ E → F t j = Q.eval (j : ℝ) :=
    ⟨Q.taylor (-(min 0 (s * t) : ℤ) : ℝ), (Q.degree_taylor _).trans_lt (lt.trans (Nat.cast_lt.2 E.lt_succ_self)), fun j c => by
      obtain ⟨i, rfl⟩ := Int.le.dest (show min 0 (s * t) ≤ j by omega)
      simpa [Polynomial.taylor_eval] using val i (by omega)⟩
  refine (val _ (.inl rfl)).trans ?_
  rw [eval_eq_sum lt, Polynomial.eval_finsetSum, mul_sum]
  exact sum_congr rfl fun j z => by
    rw [← Int.cast_natCast j, ← val j (.inr (by simpa using z)), show F t j = _ from eq j z t m]; simp [mul_assoc]

namespace Setup
variable {k I : Type} [CommRing k] {X : Variety k} [e : Standard X] [base : Base X d] {S : Setup d X} {a b c g : X.G} {n : I → ℕ+}

theorem nonneg (S : Setup d X) (m : ℕ) : 0 ≤ e.degree (m • S.x.deg) := map_nsmul e.degree .. ▸ nsmul_nonneg (S.pos · |>.le) m

omit base in
theorem Above.nonneg {m t} (h : Above m t g) : 0 ≤ e.degree g := fun j => le_trans (b := (m * (t + 1) : ℤ)) (by dsimp; positivity) (h j)

omit base in
theorem Twist.of_le (le : e.degree b ≤ e.degree c) : Twist n b fun i => (n i : ℕ) • c := ⟨.smul .refl c, fun _ => by simpa only [map_nsmul] using nsmul_le_nsmul_right le _⟩

theorem jets_eq {t : I → ℕ} {a c : I → X.G} (ht : Short (n ·) t) (ha : ShortDeg (n ·) a) (big : ∀ i, S.Big (t i) (a i)) (hc : Twist n b c) : ∀ᶠ ν in S.counts b, ∀ p, Path ν.l n p →
    ν.jets (t <| p ·) (a <| p ·) (c <| p ·) = ν.at d p (S.full 0 <| a ·) c - ν.at d p (fun i => S.full (t i) (a i)) c := by
  have := S.F.cardHasFewDigits_of_shortDeg ha
  have zero (a) : S.full 0 a = S.𝒜.const (S.lin a ⊤) := inf_eq_left.2 fun _ _ _ => by simp [mem_near_bot, mem_row]
  refine (Rule.add (onto_full ht ha big) Maps.one.cast (by simpa only [zero] using bundle_full (.const 0) ha fun i => (big i).mono le_rfl (by simp) (by simp))
    (bundle_near ht ha big .bot) (bundle_near ht ha big .top) hc hc).holds.mono fun ν h p path => ?_
  have := path.small (S := S) ha
  refine (h d p path inferInstance inferInstance).symm.trans ?_
  simp only [zero]; congr; ext; simp [omega]

def Count.thick (ν : S.Count) (t : ℕ) (a c : X.G) : ℝ := ν.jets (t * ·) (fun n => (n : ℕ) • a) fun n => (n : ℕ) • c

theorem _root_.Arakelov.Digit.IsPoly.sub {f g h : ℕ → ℝ} {D'} : IsPoly D N f → IsPoly E N g → (∀ t ≤ N, h t = f t - g t) → D ≤ D' → E ≤ D' → IsPoly D' N h
  | ⟨P, a, p⟩, ⟨Q, b, q⟩, e, l, l' => ⟨P - Q, (P.degree_sub_le Q).trans_lt (max_lt (a.trans_le (mod_cast l)) (b.trans_le (mod_cast l'))), by simp +contextual [e, p, q]⟩

theorem poly_outer {t} (big : S.Big t a) (le : e.degree b ≤ e.degree c) (pos : 0 ≤ e.degree g) (N) :
    ∀ᶠ ν in S.counts b, IsPoly (card S.𝒜.ι) N fun j => ν.thick t a (c + j • g) := by
  have key {K : ∀ _ : ℕ+, S.𝒜.Sub Unit} (h : IsBundle (fun n => n) K) := (range (N + 1)).eventually_all.2 fun j _ =>
    count_twist (bundle_near (.times t) (.smul .refl a) big.smul h) ((Twist.of_le le).add (.times j) pos) (.smul .refl g) fun _ => map_nsmul e.degree .. ▸ nsmul_nonneg pos _
  filter_upwards [key .top, key .bot] with ν x y
  have path : Path ν.l (fun n => n) id := .of_forall fun _ => rfl
  have := path.small (S := S) (.smul .refl a)
  exact isPoly fun j l => by
    simpa [Count.thick, Count.jets, Count.at, mul_sub, smul_smul, add_smul, add_assoc, mul_comm] using congr($(x j (by simp; omega) d id path) - $(y j (by simp; omega) d id path))

omit base in
theorem Above.le {m m' t t' : ℕ} (h : Above m t a) (l : m' ≤ m := by omega) (l' : t' ≤ t := by simp) : Above m' t' a := h.mono l l' (by simp)

omit base in
theorem Above.up {m t : ℕ} (h : Above m t a) (p : 0 ≤ e.degree b) : Above m t (a + b) := h.mono le_rfl le_rfl (by rwa [add_sub_cancel_left])

theorem poly_inner (pos : 0 ≤ e.degree g) : ∃ m, ∀ {t a b c}, Above m t a → e.degree b ≤ e.degree c → ∀ N,
    ∀ᶠ ν in S.counts b, IsPoly (card S.𝒜.ι) N fun j => ν.thick t (a + j • g) c := by
  choose y deg unit using fun α => S.𝒜.unit α g pos
  obtain ⟨N, dvd⟩ := (eventually_all.2 fun α => (S.𝒜.chart α).exists_cofactor (deg α) (unit α)).exists
  have rad := (S.𝒜.irr_le N).trans (Ideal.radical_mono (J := .span (.range y)) (Ideal.span_le.2 (Set.range_subset_iff.2 fun α =>
    have ⟨_, _, e⟩ := dvd α; Ideal.mem_of_dvd _ (Dvd.intro _ e) (Ideal.subset_span ⟨α, rfl⟩))))
  obtain ⟨m, H⟩ := exists_koszul_power (diagonal X) (s := fun α => ⟨_, _, left_deg (deg α)⟩) ((X.fst X).irr_le.trans (Ideal.radical_le_radical_iff.2
    ((Ideal.map_mono rad).trans ((Ideal.map_radical_le _).trans_eq (by rw [Ideal.map_span, ← Set.range_comp]; rfl))))) fun _ => Sum.rec pos fun a => (congrFun (map_zero e.degree) a).ge
  refine ⟨S.m + m, fun {t a b c} big le N => ?_⟩
  have up (j : ℕ) : 0 ≤ e.degree (j • g) := map_nsmul e.degree .. ▸ nsmul_nonneg pos j
  have key {t} (big : Above (S.m + m) t a) := (range (N + 1)).eventually_all.2 fun j _ =>
    count_power (S := S) (n := fun n => n) (b := b) (c := fun n => (n : ℕ) • c) (v := fun n => (n : ℕ) • g) (δ := 0) (w := 0) (y := fun j n => left (y j) ^ (n : ℕ)) (.times t)
      (.smul .refl (a + j • g)) (fun j => ⟨.power _ .refl, fun n => by simpa using left_deg (X.pow_mem (deg j) n)⟩) (.const 0) (.smul .refl g) (.const 0) (.smul .refl a)
      (fun _ => by simpa using Twist.of_le le)
      (fun q n => by simpa [mul_smul, -smul_add] using And.intro ((((big.up (up j)).smul n).up (up (q * n))).le (m' := S.m) (l' := le_rfl)) ((big.smul n).le (m' := S.m) (l' := le_rfl)))
      fun φ s f hs pos => by
        have (a s : X.G) (n : ℕ) (T : Finset S.𝒜.ι) : (a + #T • n • g, s) = (a, s) + ∑ _j ∈ T, n • (g, 0) := by simp
        simpa only [this, Pi.zero_apply, smul_zero, add_zero] using! H _ (φ ·) _ _ _ f ((ShortDeg.smul .refl (a + j • g)).prod ((ShortDeg.smul .refl a).add hs)) (.times t)
          (fun i => Sum.rec (((big.up (up j)).smul _).le (m' := m) (l' := le_rfl)) (((big.smul _).up (pos i)).le (m' := m) (l' := le_rfl))) fun _ => .refl
  filter_upwards [key big, key (t := 0) big.le,
    (range (N + 1)).eventually_all.2 fun j _ => jets_eq (S := S) (n := fun n => n) (.times t) (.smul .refl _) (fun n => ((big.up (up j)).smul n).le) (.of_le le)] with ν x y z
  have path : Path ν.l (fun n => n) id := .of_forall fun _ => rfl
  have same (t j q : ℕ) : ν.at d id (fun n : ℕ+ => S.full (t * n + q * 0) ((n : ℕ) • (a + j • g) + q • (n : ℕ) • g)) (fun n => (n : ℕ) • c) =
      ν.at d id (fun n : ℕ+ => S.full (t * n) ((n : ℕ) • (a + (j + q) • g))) fun n => (n : ℕ) • c :=
    congrArg _ (funext fun n => congrArg (fun a => Obj.mk (S.full _ a) _) (by module))
  let f (t j : ℕ) := ν.at d id (fun n : ℕ+ => S.full (t * n) ((n : ℕ) • (a + j • g))) fun n => (n : ℕ) • c
  exact .sub (f := f 0) (g := f t) (isPoly fun j l => by simpa only [f, ← same, Pi.zero_apply, smul_zero, add_zero] using! y j (by simp; omega) id path)
    (isPoly fun j l => by simpa only [f, ← same, Pi.zero_apply, smul_zero, add_zero] using! x j (by simp; omega) id path)
    (fun j l => by simpa only [f, zero_mul] using! z j (by simpa) id path) le_rfl le_rfl

variable (S) in
def Slopes (D : ℕ) (v w : X.G) : Prop := ∀ N g, ∀ᶠ m : ℕ in atTop, ∀ b c, (∀ t ≤ N, e.degree b ≤ e.degree (c + t • w)) →
  ∀ᶠ ν in S.counts b, Lead d D N (ν.line (c + (g + m • S.x.deg)) / d.factorial) fun t => ν.thick t (g + m • S.x.deg + t • v) (c + t • w)

theorem Slopes.inner {v w z} (h : S.Slopes D v w) (pos : 0 ≤ e.degree z) (s : ℤ) : S.Slopes (D + card S.𝒜.ι) (v + s • z) w := fun N g => by
  obtain ⟨M, poly⟩ := S.poly_inner pos
  filter_upwards [(range (card S.𝒜.ι + 1)).eventually_all.2 fun j _ => h N (g + j • z),
    (Icc 1 N).eventually_all.2 fun t _ => eventually_le S.pos (g + t • v + min 0 (s * t) • z) (M * (t + 1))] with m x big b c le
  filter_upwards [(Finset.eventually_all _).2 fun j z => x j z b c le, (Icc 1 N).eventually_all.2 fun t z => poly (big t z) (le t (mem_Icc.1 z).2) _] with ν x y
  convert Lead.slope (F := fun t j => ν.thick t (g + m • S.x.deg + t • v + j • z) (c + t • w)) (L := fun j => ν.line (c + (g + j • z + m • S.x.deg)) / d.factorial) s
    (fun j z => by convert x j z using 3; module) fun t z => by convert y t z using 3; module using 3 <;> module

theorem Slopes.outer {v w z} (h : S.Slopes D v w) (hw : 0 ≤ e.degree w) (pos : 0 ≤ e.degree z) (s : ℤ) : S.Slopes (D + card S.𝒜.ι) v (w + s • z) := fun N g => by
  filter_upwards [h N g, (Icc 1 N).eventually_all.2 fun t _ => S.eventually_big t (g + t • v)] with m x big b c le
  have up (j t : ℕ) : e.degree b ≤ e.degree (c + j • z + t • w) := by
    simp only [map_add, map_nsmul]; exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (by simpa using le 0) (nsmul_nonneg pos _)) (nsmul_nonneg hw _)
  filter_upwards [(range (card S.𝒜.ι + 1)).eventually_all.2 fun j _ => x b _ fun t _ => up j t, (Icc 1 N).eventually_all.2 fun t k =>
    poly_outer (b := b) (c := c + t • w + min 0 (s * t) • z) (big t k) (by
      obtain e | e := min_choice 0 (s * t) <;> rw [e]; exacts [by simpa using up 0 t, by convert le t (mem_Icc.1 k).2 using 2; module]) pos _] with ν x y
  convert Lead.slope (F := fun t j => ν.thick t (g + m • S.x.deg + t • v) (c + t • w + j • z)) (L := fun j => ν.line (c + j • z + (g + m • S.x.deg)) / d.factorial) s
    (fun j z => by convert x j z using 3; module) fun t z => by convert y t z using 3 <;> module using 3 <;> module

def Count.comp (ν : S.Count) (t : ℕ) (c : X.G) : S.Count :=
  ⟨ν.l, ν.dvd, fun r O => ν.val (r + d) (fun n => ⟨S.near (t * n) (O n).a (O n).K, (n : ℕ) • c⟩) - ν.val (r + d) fun n => ⟨S.near (V := (O n).V) (t * n) (O n).a ⊥, (n : ℕ) • c⟩,
    fun h => congrArg₂ _ (ν.congr (h.mono fun _ e => by rw [e])) (ν.congr (h.mono fun _ e => by rw [e]))⟩

end Setup
end Arakelov.Digit
