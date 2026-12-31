import ArtinConjecture.AllFields.EveryField.LocalAtP.FormalSecant.Sections
import ArtinConjecture.AllFields.EveryField.LocalAtP.FormalSecant.Commutator
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.Form
open Function Gal TwoLegCoordinates
variable {κ A B ι : Type} [Field κ] [CommRing A] [CommRing B] {k N d : ℕ} {S R : ArtinLocalAlgebra κ}

theorem tmul_eq (s : Fin 3 → A) (y00 y01 y02 y10 y11 y12 y20 y21 y22 z00 z01 z02 z10 z11 z12 z20 z21 z22 : A) :
    tmul s !![y00, y01, y02; y10, y11, y12; y20, y21, y22] !![z00, z01, z02; z10, z11, z12; z20, z21, z22] =
    !![y00 * z00 + s 0 * s 1 * y01 * z10 + s 0 * s 2 * y02 * z20, y00 * z01 + y01 * z11 + s 2 * y02 * z21,
        y00 * z02 + s 1 * y01 * z12 + y02 * z22;
      y10 * z00 + y11 * z10 + s 2 * y12 * z20, s 1 * s 0 * y10 * z01 + y11 * z11 + s 1 * s 2 * y12 * z21,
        s 0 * y10 * z02 + y11 * z12 + y12 * z22;
      y20 * z00 + s 1 * y21 * z10 + y22 * z20, s 0 * y20 * z01 + y21 * z11 + y22 * z21,
        s 2 * s 0 * y20 * z02 + s 2 * s 1 * y21 * z12 + y22 * z22] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tmul, Fin.sum_univ_three]
def lowInv (s n : Fin 3 → A) : Mat 2 A := low ![-n 0, -n 1, s 1 * n 0 * n 1 - n 2]
def conj (s n : Fin 3 → A) (M : Mat 2 A) : Mat 2 A := tmul s (tmul s (low n) M) (lowInv s n)
local macro "entries" : tactic => `(tactic| 
  (simp only [conj, lowInv, low, Matrix.cons_val, tmul_eq, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
   all_goals simp <;> and_intros <;> ring1))

theorem tmul_assoc (s : Fin 3 → A) (x y z) : tmul s (tmul s x y) z = tmul s x (tmul s y z) := by
  rw [x.eta_fin_three, y.eta_fin_three, z.eta_fin_three]; entries
theorem tmul_one (s : Fin 3 → A) (x) : tmul s x 1 = x := by rw [x.eta_fin_three, Matrix.one_fin_three]; entries
theorem one_tmul (s : Fin 3 → A) (x) : tmul s 1 x = x := by rw [x.eta_fin_three, Matrix.one_fin_three]; entries
theorem lowInv_mul (s n : Fin 3 → A) : tmul s (lowInv s n) (low n) = 1 := by rw [Matrix.one_fin_three]; entries
theorem eq_of_conj {s n : Fin 3 → A} {M M'} (h : tmul s (low n) M' = tmul s (conj s n M) (low n)) : M' = M := by
  rw [conj, tmul_assoc, lowInv_mul, tmul_one] at h
  simpa only [← tmul_assoc, lowInv_mul, one_tmul] using congrArg (tmul s (lowInv s n)) h
theorem map_three (f : S → R) (a b c d e g h i j) : !![a, b, c; d, e, g; h, i, j].map f = !![f a, f b, f c; f d, f e, f g; f h, f i, f j] :=
  Matrix.eta_fin_three _
theorem map_conj (f : S →ₐ[κ] R) (s n M) : (conj s n M).map f = conj (f ∘ s) (f ∘ n) (M.map f) := by
  have (y z : Mat 2 S) : (tmul s y z).map f = tmul (f ∘ s) (y.map f) (z.map f) := by ext; simp only [tmul, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, apply_ite f, map_one, comp_apply]
  simp [conj, this, lowInv, low, map_three]

structure Small (s : ι → S) (m : Mat d S) : Prop where
  s : ∀ i, s i ^ 2 = 0
  m : ∀ i j a b, m i j * m a b = 0
theorem Small.conj {s : Fin 3 → S} {M} (h : Small s M) (n) : Small s (conj s n M) :=
  ⟨h.s, ent_sq.1 <| eq_bot_mono (Ideal.pow_right_mono (ent_le.2 fun _ _ => by
    simp only [Form.conj, tmul, Matrix.of_apply]
    exact Ideal.sum_mem _ fun _ _ => Ideal.mul_mem_right _ _ <|
      Ideal.mul_mem_left _ _ <| Ideal.sum_mem _ fun _ _ => Ideal.mul_mem_left _ _ (mem_ent M _ _)) 2) (ent_sq.2 h.m)⟩
def pack (s : ι → S) (m : Mat d S) : ι ⊕ Fin (d + 1) × Fin (d + 1) → S := Sum.elim s fun p => m p.1 p.2
theorem map_pack (f : S → R) (s : ι → S) (m : Mat d S) : f ∘ pack s m = pack (f ∘ s) (m.map f) := by ext (_ | _) <;> rfl

variable (κ ι d) in
theorem exists_small [Finite ι] : ∃ (U : ArtinLocalAlgebra κ) (s : ι → U) (m : Mat d U), Small s m ∧ Gen (pack s m) ∧
    ∀ {S : ArtinLocalAlgebra κ} {a : ι → S} {b}, Small a b → ∃ f : U →ₐ[κ] S, f ∘ s = a ∧ m.map f = b := by
  obtain ⟨U, u, g, h⟩ := IsSquareZeroFamily.rep κ fun i : ι ⊕ Fin (d + 1) × Fin (d + 1) => i.isRight
  refine ⟨U, u ∘ .inl, .of fun i j => u (.inr (i, j)), ⟨fun _ => h.1 _, fun _ _ _ _ => h.2 _ rfl _ rfl⟩, ?_, fun {S a b} H => ?_⟩
  · convert g.gen; ext (_ | _) <;> rfl
  obtain ⟨f, e⟩ := g.hom S (pack a b) ⟨Sum.rec H.s fun _ => (sq _).trans (H.m ..), by simp [pack, H.m]⟩
  exact ⟨f, funext fun i => congrFun e (.inl i), Matrix.ext fun i j => congrFun e (.inr (i, j))⟩

structure TripodSection (Z : Tripod κ) where
  pt : ∀ {S : ArtinLocalAlgebra κ}, (Fin 3 → S) → Mat 2 S → Z.X S
  s : ∀ {S : ArtinLocalAlgebra κ} {s} {m : Mat 2 S}, Small s m → Z.s (pt s m) = s
  m : ∀ {S : ArtinLocalAlgebra κ} {s} {m : Mat 2 S}, Small s m → Z.m (pt s m) = m
  nat : ∀ {S R : ArtinLocalAlgebra κ} (f : S →ₐ[κ] R) {s m}, Small s m → Z.map f (pt s m) = pt (f ∘ s) (m.map f)

namespace TripodSection
variable {Z : Tripod κ} (τ : TripodSection Z) {s n : Fin 3 → S} {M : Mat 2 S}
def fr (s n : Fin 3 → S) (M : Mat 2 S) : Z.X S := Z.act n (τ.pt s (conj s n M))
theorem s_fr (h : Small s M) (hn : IsNilpotent n) : Z.s (τ.fr s n M) = s := by rw [fr, Z.s_act _ _ hn, τ.s (h.conj n)]
theorem m_fr (h : Small s M) (hn : IsNilpotent n) : Z.m (τ.fr s n M) = M := by
  have := Z.m_act n (τ.pt s (conj s n M)) hn
  rw [τ.s (h.conj n), τ.m (h.conj n)] at this
  exact eq_of_conj this
theorem map_fr (f : S →ₐ[κ] R) (h : Small s M) (hn : IsNilpotent n) : Z.map f (τ.fr s n M) = τ.fr (f ∘ s) (f ∘ n) (M.map f) := by
  rw [fr, Z.map_act _ _ _ hn, τ.nat f (h.conj n), map_conj, fr]
theorem flag (h : Small s M) (hn : IsNilpotent n) (up : Upper M) (i : Fin 2) {a : S} (ha : a ^ 2 = 0) (z : M i.castSucc i.succ = 0) {n' M'}
    (e : tmul s (low n) (low (Pi.single i.castSucc a)) = low n') (e' : conj s n' M' = conj s n M) : Z.G S (τ.fr s n' M') = Z.G S (τ.fr s n M) := by
  rw [← Z.flag S (τ.fr s n M) i a ⟨2, ha⟩ (by rwa [τ.m_fr h hn]) (by rwa [τ.m_fr h hn]), fr, fr,
    Z.act_act n _ n' _ hn ⟨2, by ext; simp [Pi.single_apply, ha]⟩ (by rwa [τ.s (h.conj n)]), e']

theorem up {a b c : S} : Upper !![0, a, b; 0, 0, c; 0, 0, 0] := by simp [Upper, Fin.forall_fin_succ]
theorem sm {v} (h : Nine S v) : Small (d := 2) ![v 0, v 1, v 2] !![0, v 6, v 7; 0, 0, v 8; 0, 0, 0] := by
  constructor <;> simp [Fin.forall_fin_succ, h.1, h.2]
theorem nil {v} (h : Nine S v) : IsNilpotent ![v 3, v 4, v 5] := ⟨2, by simp [funext_iff, Fin.forall_fin_succ, h.1]⟩
def ratio (S : ArtinLocalAlgebra κ) (v : Fin 9 → S) : S := Z.G S (τ.fr ![v 0, v 1, v 2] ![v 3, v 4, v 5] !![0, v 6, v 7; 0, 0, v 8; 0, 0, 0])
theorem ratio_eq (r s t a b c u v w : S) :
    τ.ratio S ![r, s, t, a, b, c, u, v, w] = Z.G S (τ.fr ![r, s, t] ![a, b, c] !![0, u, v; 0, 0, w; 0, 0, 0]) := rfl
theorem of_nine {r s t a b c u v w : S} (h : Nine S ![r, s, t, a, b, c, u, v, w]) :
    Small (d := 2) ![r, s, t] !![0, u, v; 0, 0, w; 0, 0, 0] ∧ IsNilpotent ![a, b, c] := ⟨sm h, nil h⟩

theorem flat {r s a y : S} (hr : r ^ 2 = 0) (hs : s ^ 2 = 0) (ha : a ^ 2 = 0) (hy : y ^ 2 = 0) :
    Z.G S (τ.fr ![r, s, 0] ![a, 0, 0] !![0, y, 0; 0, 0, 0; 0, 0, 0]) = Z.G S (τ.fr ![r, s, 0] ![0, 0, 0] !![0, y, 0; 0, 0, 0; 0, 0, 0]) := by
  rw [← ratio_eq, ← ratio_eq]
  refine commutator τ.ratio
    (fun S R f v h => ?_) (fun S v h z e => ?_) (fun S r s t a b y ha h => ?_) (fun S r s t a b y hb h => ?_) hr hs ha hy
  · rw [ratio, ratio, ← Z.nat f _ (by simp only [τ.m_fr (sm h) (nil h), up]), τ.map_fr f (sm h) (nil h), map_three]
    simp only [comp_vec, comp_nil, map_zero, comp_apply]
  · apply Z.good <;> simp [τ.m_fr (sm h) (nil h), τ.s_fr (sm h) (nil h), up] <;> tauto
  · rw [ratio_eq, ratio_eq]; refine τ.flag (of_nine h).1 (of_nine h).2 up 0 ha rfl ?_ ?_ <;> entries
  · rw [ratio_eq, ratio_eq]; refine τ.flag (of_nine h).1 (of_nine h).2 up 1 hb rfl ?_ ?_ <;> entries
end TripodSection

variable {Z : Tripod κ} {P : Pair κ k} {G : ∀ S, P.X S → S}
end ArtinAllFields.EF.LocalAtP.Form
