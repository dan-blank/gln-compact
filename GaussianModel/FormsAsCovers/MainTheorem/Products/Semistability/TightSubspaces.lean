import GaussianModel.FormsAsCovers.MainTheorem.Products.Semistability.SemistableSteps

noncomputable section

namespace FormsAsCovers.Summit.Products

open Row Finset

variable {L L' : Type*} [Row L] [Row L'] {w θ : Weight} {A B A' B' X Y N : L} {S : L → L'} {κ h e e' γ m ζ : ℝ}

structure Tight (w : Weight) (A B : L) (e : ℝ) : Prop where
  least : Least w A B A e
  top : w.val B ≤ w.val A + e

namespace Tight

theorem le (t : Tight w A B e) : A ≤ B := t.least.right

theorem mono (t : Tight w A B e) (l : e ≤ e') : Tight w A B e' := ⟨t.least.mono l, by linarith [t.top]⟩

theorem last (t : Tight w A B e) : Least w A B B (2 * e) := ⟨t.le, le_rfl, fun _ a b => by linarith [t.top, t.least.le a b]⟩

end Tight

structure Close (A A' : L) (ζ : ℝ) : Prop where
  le : A ≤ A'
  len : len A' ≤ len A + ζ
  φ : φ A' ≤ φ A + ζ
  wide : wide A' ≤ wide A + ζ

def Weight.norm (w : Weight) : ℝ := w.m + w.s + |w.l|

theorem Close.val (c : Close A A' ζ) (w : Weight) : |w.val A' - w.val A| ≤ w.norm * ζ := by
  have k {x y : ℝ} (a : x ≤ y) (b : y ≤ x + ζ) (t : ℝ) := abs_le.1 (show |t * (y - x)| ≤ |t| * ζ by rw [abs_mul, abs_of_nonneg (sub_nonneg.2 a)]; gcongr; linarith)
  have a := abs_of_nonneg w.m_nonneg ▸ k (φ_mono c.le) c.φ w.m
  have b := abs_of_nonneg w.s_nonneg ▸ k (wide_mono c.le) c.wide w.s
  have c := k (len_mono c.le) c.len w.l
  simp only [abs_le, Weight.val, Weight.norm]; constructor <;> linarith

theorem Close.sup (c : Close A A' ζ) (l : A ≤ N) : Close N (A' ⊔ N) ζ :=
  have k := le_inf c.le l
  ⟨le_sup_right, by linarith [len_mod A' N, len_mono k, c.len], by linarith [φ_mod A' N, φ_mono k, c.φ], by linarith [wide_mod A' N, wide_mono k, c.wide]⟩

theorem Tight.trim (t : Tight w A' B' e) (a : Close A A' ζ) (b : Close B B' ζ) (l : A ≤ B) : Tight w A B (e + 2 * (w.norm * ζ)) :=
  ⟨⟨le_rfl, l, fun _ x y => by linarith [t.least.le le_sup_left (sup_le t.le (y.trans b.le)), abs_le.1 (a.val w), abs_le.1 ((a.sup x).val w)]⟩,
    by linarith [t.top, abs_le.1 (a.val w), abs_le.1 (b.val w)]⟩

structure IsGeneral (S : L → L') : Prop where
  mono : Monotone S
  general (X : L) (Z : L') : ∃ f : Map L L', (∀ Y, f.map Y ≤ S Y) ∧ Close (f.map X ⊔ Z) (S (X ⊓ f.comap Z) ⊔ (f.map X ⊔ Z)) 0

theorem Map.len_sub_le (f : Map L L') {Z Z' : L'} (l : X ≤ Y) (k : Z ≤ Z') : len (f.map Y ⊔ Z') - len (f.map X ⊔ Z) ≤ len Y - len X + (len Z' - len Z) := by
  have m := len_mod (f.map Y ⊔ Z) Z'
  rw [sup_assoc, sup_of_le_right k] at m
  linarith [f.len_eq X Z, f.len_eq Y Z, len_mono (inf_le_inf_right (f.comap Z) l), len_mono (le_inf (le_sup_right (a := f.map Y)) k)]

theorem IsGeneral.wide_le (s : IsGeneral S) (w : ∀ X, wide X = len (S X)) (sum : Tight (θ.both κ) A B e) (first : Tight θ A B e) (last : Tight θ (S A) (S B) e)
    (κp : 0 ≤ κ) {k : ℕ} (size : wide B - wide A < k * ζ) (l : Y ≤ B) (a : A ≤ Y) : wide B - wide Y ≤ k * (len B - len Y + 3 * e) + κ * ζ := by
  have ep := first.least.nonneg
  by_contra! bad
  suffices ∀ i ≤ k, ∃ Z Z', S A ≤ Z ∧ Z ≤ Z' ∧ Z ≤ S Y ∧ Z' ≤ S B ∧ len Z' - len Z ≤ i * (len B - len Y) ∧ θ.val Z' ≤ θ.val (S A) + i * (2 * e) ∧
      len (S A) + i * ζ ≤ len Z' by
    obtain ⟨Z, Z', -, -, -, b, -, -, c⟩ := this k le_rfl
    linarith [len_mono b, w A, w B]
  intro i
  induction i with
  | zero => exact fun _ => ⟨S A, S A, le_rfl, le_rfl, s.mono a, s.mono first.le, by simp, by simp, by simp⟩
  | succ i ih =>
    intro lt
    obtain ⟨Z, Z', z, zz, zy, zb, near, val, long⟩ := ih (by omega)
    obtain ⟨f, le, gen⟩ := s.general B Z'
    replace gen := (len_mono le_sup_left).trans gen.len
    have az := z.trans zz
    have n := f.len_sub_le l zz
    push_cast
    refine ⟨f.map Y ⊔ Z, f.map B ⊔ Z', z.trans le_sup_right, sup_le_sup (f.gc.monotone_l l) zz, sup_le (le _) zy, sup_le (le _) zb, by linarith,
      by linarith [first.last.low.map f (le A) az], not_lt.1 fun short => ?_⟩
    have q := sum.last.le (le_inf first.le (f.gc.le_u ((le A).trans az))) inf_le_left
    simp only [Weight.val_both, w] at q bad
    have ik : (i : ℝ) + 1 ≤ k := mod_cast lt
    linarith [f.le θ B Z', last.least.le (az.trans le_sup_right) (sup_le (le B) zb), len_mono (sup_le (le Y) zy), mul_nonneg i.cast_nonneg ep,
      mul_le_mul_of_nonneg_left (show len B - len (B ⊓ f.comap Z') ≤ ζ by linarith [f.len_eq B Z']) κp,
      mul_le_mul_of_nonneg_right ik (show 0 ≤ len B - len Y + 3 * e by linarith [len_mono l])]

end FormsAsCovers.Summit.Products
