import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Product.Summand
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Cells.Ranks

noncomputable section

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over Matrix MulOpposite
open GaussianFoundations.TestsBoundedBy (even odd spare)

local infixl:70 " ⬝ " => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {K L ι κ : Type} [OpField K] [OpField L] [Fintype ι] [DecidableEq ι] [Fintype κ] {α β γ : ι → Type} [∀ l, Fintype (α l)] [∀ l, Fintype (β l)] [∀ l, Fintype (γ l)]

def stack (W : ∀ l, Matrix (α l) κ K) : Matrix (Σ l, α l) κ K := .of fun p => W p.1 p.2

theorem rk_stack_le (W : ∀ l, Matrix (α l) κ K) : Mx.rk (stack W) ≤ ∑ l, Mx.rk (W l) := by
  classical
  rw [show stack W = ∑ l, (Matrix.of fun (p : Σ l, α l) (i : α l) => if p = ⟨l, i⟩ then (1 : K) else 0) ⬝ W l by
    ext p k; simp only [Matrix.sum_apply, mul_apply, of_apply, ← Fintype.sum_sigma']; simp [stack]]
  exact (Finset.le_sum_of_subadditive (Mx.rk : Matrix (Σ l, α l) κ K → ℝ) Mx.rk_zero.le Mx.rk_add_le _ _).trans (Finset.sum_le_sum fun _ _ => Mx.rk_mul_le_right ..)

theorem rk_stack_near (U : ∀ l, Matrix (α l) κ K) (T : ∀ l, Matrix (α l) (β l) K) (W : ∀ l, Matrix (β l) κ K) : Mx.rk (stack U) ≤ Mx.rk (stack W) + ∑ l, Mx.rk (U l - T l * W l) := by
  rw [show stack U = blockDiagonal' T ⬝ stack W + stack fun l => U l - T l * W l by
    ext ⟨l, i⟩ k; rw [Matrix.add_apply, mul_apply, Fintype.sum_sigma, Fintype.sum_eq_single l fun _ n => by simp [blockDiagonal'_apply_ne _ _ _ n.symm]]; simp [stack, mul_apply]]
  exact (Mx.rk_add_le ..).trans (add_le_add (Mx.rk_mul_le_right ..) (rk_stack_le _))

def pair (A B : ∀ l, Matrix (β l) (α l) K) (W : ∀ l, Matrix (α l) κ K) : ℝ := Mx.rk (stack fun l => fromCols (A l * W l) (B l * W l))

theorem pair_le {A B : ∀ l, Matrix (β l) (α l) K} (W : ∀ l, Matrix (α l) κ K) {E : ∀ l, Matrix (β l) (β l) K} {S : ∀ l, Matrix (γ l) (β l) K} (a : ∀ l, E l * A l = A l) (b : ∀ l, E l * B l = B l)
    (s : ∀ l, S l * E l = S l) : pair A B W ≤ pair (fun l => S l * A l) (fun l => S l * B l) W + ∑ l, (Mx.rk (E l) - Mx.rk (S l)) := by
  classical
  choose T reg _ using fun l => Mx.regular (S l)
  refine (rk_stack_near _ (fun l => E l * T l) _).trans (add_le_add le_rfl (Finset.sum_le_sum fun l _ => ?_))
  have := rk_frobenius (S l) (E l) (1 - T l * S l)
  rw [s, Matrix.mul_sub (S l), ← Matrix.mul_assoc, reg, Matrix.mul_one, sub_self, Mx.rk_zero] at this
  refine le_trans (le_of_eq (congrArg Mx.rk ?_)) ((Mx.rk_mul_le_left (E l * (1 - T l * S l)) (fromCols (A l * W l) (B l * W l))).trans (by linarith))
  rw [Matrix.mul_sub, Matrix.sub_mul]; simp only [Matrix.mul_one, mul_fromCols, ← Matrix.mul_assoc, a, b]

theorem rk_op_le {α β : Type} [Fintype α] [Fintype β] (x : K) (M : Matrix α β K) : Mx.rk (op x • M) ≤ Mx.rk M := by
  classical exact (congrArg Mx.rk (op_smul_eq_mul_diagonal M x)).trans_le (Mx.rk_mul_le_left ..)

theorem rk_smul_le {α β : Type} [Fintype α] [Fintype β] (x : K) (M : Matrix α β K) : Mx.rk (x • M) ≤ Mx.rk M := by
  classical exact (congrArg Mx.rk (smul_eq_diagonal_mul M x)).trans_le (Mx.rk_mul_le_right ..)

namespace Ground.SplitsAt
variable {B : Ground} {I : Type} [Countable I] {𝒰 : Ultrafilter I} (h : B.SplitsAt 𝒰) (c : B.Cell 𝒰) (m : ℕ) {U : Set Site} (u : U.Countable)

theorem rk_loc_le {α β : Type} [Fintype α] [Fintype β] (M : Matrix α β h.ring) : Mx.rk (M.map (h.loc c m)) ≤ Mx.rk (M.map h.ring.subtype) := by
  obtain ⟨Q, a, e, r⟩ := h.exists_left c m (x := M.map h.ring.subtype) (M · · |>.2)
  obtain ⟨k, z, one⟩ := exists_one a
  have : Mx.rk (a.map (c.ρ m)) ≤ Mx.rk (a.map (B.generic 𝒰)) := (le_total 0 k).elim (fun p => by rw [one, one]; exact mul_le_mul_of_nonneg_left ((h.specialises c m).le z) p) fun p =>
    (one _).trans_le ((mul_nonpos_of_nonpos_of_nonneg p (norm_nonneg _)).trans (Mx.rk_nonneg _))
  rw [show a.map (c.ρ m) = Q.map (c.ρ m) * M.map (h.loc c m) from h.map_eq c m (M · · |>.2) e, e] at this
  linarith [Mx.rk_sylvester (Q.map (c.ρ m)) (M.map (h.loc c m)), Mx.rk_mul_le_right (Q.map (B.generic 𝒰)) (M.map h.ring.subtype)]

include h u

theorem rk_smul_idem {α : Type} [Fintype α] {W : Matrix α κ (Op (c.Λ m).L)} (on : Lies (.range odd ∪ even '' U) W)
    (keeps : ∀ a : B.seqs I, Lies Uᶜ a.1 → ∃ C : Matrix κ κ (Op (c.Λ m).L), c.ρ m a • W = W * C) {b : B.seqs I} (i : B.generic 𝒰 (b * b) = B.generic 𝒰 b) (o : Lies Uᶜ b.1) :
    Mx.rk (c.ρ m b • W) ≤ ‖B.generic 𝒰 b‖ * Mx.rk W := by
  classical
  have := le_of_split (μ := fun q => Mx.rk (c.ρ m q • W) / (Fintype.card α + 1)) u (fun q => ⟨div_nonneg (Mx.rk_nonneg _) (by positivity), (div_le_iff₀' (by positivity)).2 ?_⟩)
    (fun {q b} i o k => ?_) (fun {g} q f => ?_) i o
  · rwa [RingHom.map_one, one_smul, ← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)] at this
  · rw [smul_eq_diagonal_mul]
    exact (Mx.rk_mul_le_left ..).trans (le_trans (by simp) (mul_le_mul (le_add_of_nonneg_right zero_le_one) ((h.specialises c m).le q) (norm_nonneg _) (by positivity)))
  · obtain ⟨C, e⟩ := keeps b o
    replace e : c.ρ m b • c.ρ m q • W = (c.ρ m q • W) * C := by rw [smul_smul, ← (k.map (c.ρ m)).eq, mul_smul, e, Matrix.smul_mul]
    rw [← add_div, k.eq, ((Commute.one_right q).sub_right k).eq, _root_.map_mul, _root_.map_mul, _root_.map_sub, RingHom.map_one, mul_smul, mul_smul]; congr 1
    replace i := h.idem i c m
    generalize c.ρ m q • W = V, c.ρ m b = p at e i
    have := rk_frobenius (Matrix.diagonal fun _ : α => 1 - p) V C
    rw [Matrix.mul_assoc, ← e, ← smul_eq_diagonal_mul, ← smul_eq_diagonal_mul, smul_smul, one_sub_mul, i, sub_self, zero_smul, Mx.rk_zero] at this
    exact le_antisymm (le_trans (by simp [← add_smul]) (Mx.rk_add_le ..)) (by linarith)
  refine congrArg (· / _) ((congrArg Mx.rk (Matrix.ext fun i j => ?_)).trans (Mx.rk_copy (spare g)))
  exact (congrArg₂ (· * ·) (c.smul m g (a := q) (b := copy g q) rfl) (congrFun₂ (on.fixed (g := spare g) (by
    rintro _ (⟨t, rfl⟩ | ⟨t, n, rfl⟩); exacts [by simp, by simp [f t n]])) i j).symm).trans (smul_mul' ..).symm

end Ground.SplitsAt

variable {P : Type} [Limit.Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {G : Weak.Degrees H} {n : ι → Deg H → ℕ} {a b : Deg H} {θ r e : ℝ}

local notation "𝐡" => Tests.Space.polar H

theorem exists_common_den (big : X.IsBig H) {k : ℕ} {w : Fin k → Y.flat.Fn} (m : ∀ i, w i ∈ Y.wideSec ↑(b - a)) (p : 0 < θ) {c} (e : c = b + θ • 𝐡) :
    ∃ σ ∈ Weak.terms Y ↑(c - b), IsUnit (Y.seq σ) ∧ ∀ i, ∃ γ ∈ Weak.terms Y ↑(c - a), Y.seq σ * w i = Y.seq γ := by
  induction k generalizing θ c with
  | zero => obtain ⟨σ, x, -, -, u, -⟩ := Weak.Rows.exists_left (Y := Y) (a := a) big (zero_mem _) p e; exact ⟨σ, x, u, nofun⟩
  | succ k ih =>
    obtain ⟨σ, x, u, old⟩ := ih (m ·.succ) (half_pos p) rfl
    obtain ⟨τ, y, γ, z, v, new⟩ := Weak.Rows.exists_left (c := c) big (Y.wide.mul_mem_sub (m 0) (Free.seq_mem x (by rw [add_sub_cancel_left]; exact (big.smul (half_pos p)).convex)))
      (half_pos p) (e.trans (by module))
    refine ⟨_, Weak.exact_mul x y, ?_⟩; simp only [_root_.map_mul, mul_assoc]
    exact ⟨v.mul u, Fin.cases ⟨γ, z, new⟩ fun i => let ⟨_, z, q⟩ := old i; ⟨_, Weak.exact_mul z y, by rw [q, _root_.map_mul]⟩⟩

theorem rk_wide_le (big : X.IsBig H) {R : ∀ l, Weak.Rows K G (n l) Y.all.sec} {V : ∀ l, Weak.Rows _ G (n l) Y.wide.sec} {ψ : K →+* L}
    (seq : ∀ l {a b : Deg H} {s}, s ∈ Weak.terms Y ↑(b - a) → (V l).act a b (Y.seq s) = limitMatrix fun q => ((R l).act a b (s q)).map ψ) (g : G b) (p : 0 < θ)
    (thick : ∀ l, ∀ σ ∈ Weak.terms Y ↑(θ • 𝐡), IsUnit (Y.seq σ) → ∀ᶠ q in tripleUltrafilter, (R l).dim b ≤ Mx.rk ((R l).act b (b + θ • 𝐡) (σ q)) + r) (W : ∀ l, Matrix (Fin (n l a)) κ K) {t x y : Y.flat.Fn}
    (mem : ∀ i, ![t, t * x, t * y] i ∈ Y.wideSec ↑(b - a)) (old : ∀ τ ∈ Weak.terms Y ↑(b + θ • 𝐡 - a), ∀ μ ∈ Weak.terms Y ↑(b + θ • 𝐡 - a), ∀ ν ∈ Weak.terms Y ↑(b + θ • 𝐡 - a),
      Y.seq τ * x = Y.seq μ → Y.seq τ * y = Y.seq ν → ∀ᶠ q in tripleUltrafilter, pair (fun l => (R l).act a (b + θ • 𝐡) (μ q)) (fun l => (R l).act a _ (ν q)) W ≤ e) :
    pair (fun l => (V l).act a b (t * x)) (fun l => (V l).act a b (t * y)) (fun l => limitMatrix fun _ => (W l).map ψ) ≤ e + Fintype.card ι * r := by
  obtain ⟨σ, m, u, k⟩ := exists_common_den big mem p rfl
  obtain ⟨⟨τ, m₀, (e₀ : _ * t = _)⟩, ⟨μ, m₁, (e₁ : _ * (t * x) = _)⟩, ν, m₂, (e₂ : _ * (t * y) = _)⟩ := And.intro (k 0) (And.intro (k 1) (k 2))
  have w : Y.seq σ ∈ Y.wide.sec _ := Free.seq_mem m (by rw [add_sub_cancel_left]; exact (big.smul p).convex)
  refine (pair_le _ (fun l => (V l).one_mul (s := t * x) (mem 1)) (fun l => (V l).one_mul (s := t * y) (mem 2)) fun l => (V l).mul_one w).trans (add_le_add ?_ ?_)
  · simp only [fun l => (V l).mul (s := t * x) g (mem 1) w, fun l => (V l).mul (s := t * y) g (mem 2) w, e₁, e₂, seq _ m₁, seq _ m₂]
    refine le_trans (le_of_eq (congrArg Mx.rk ?_)) (le_of_tendsto (tendsto_limitMatrix _) ((old τ m₀ μ m₁ ν m₂ (by rw [← e₀, mul_assoc, e₁]) (by rw [← e₀, mul_assoc, e₂])).mono fun q =>
      (Weak.Action.rk_map ψ _).trans_le))
    have mul l (s : _ → Y.Ring) : (limitMatrix fun q => ((R l).act a (b + θ • 𝐡) (s q)).map ψ) ⬝ (limitMatrix fun _ => (W l).map ψ) = limitMatrix fun q => ((R l).act a _ (s q) * W l).map ψ := by
      simp only [Matrix.map_mul, limitMatrix_mul₂]
    simp only [mul]; ext _ (_ | _) <;> rfl
  refine (Finset.sum_le_card_nsmul _ _ r fun l _ => ?_).trans (by simp)
  rw [← _root_.map_one Y.seq, seq l (s := 1) fun _ => Y.all.one_mem_sub b, seq l m]
  exact le_of_tendsto ((tendsto_limitMatrix _).sub (tendsto_limitMatrix _)) ((thick l σ (by rwa [add_sub_cancel_left] at m) u).mono fun q k => by
    rw [Weak.Action.rk_map, Weak.Action.rk_map]; exact sub_le_iff_le_add'.2 k)

end FormsAsCovers.Summit.Prime
