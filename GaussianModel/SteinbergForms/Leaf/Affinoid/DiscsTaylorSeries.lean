import GaussianModel.SteinbergForms.Leaf.Affinoid.Basic
import GaussianModel.SteinbergForms.Leaf.Affinoid.PowerSeries

noncomputable section

namespace SteinbergForms.Leaf

open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl Coef)
open Filter
open scoped NNReal Topology
open SteinbergRankThree.Half (Sums)
open MvPowerSeries (coeff)
open Rigid

def cross {n : ℕ} (p : Fin n × Fin n) : Fin (2 * n - 1) ≃ {q : Fin n × Fin n // q.1 = p.1 ∨ q.2 = p.2} := .symm <| Fintype.equivFinOfCardEq <| by
  rw [Fintype.card_of_subtype ({p.1} ×ˢ .univ ∪ .univ ×ˢ {p.2}) (by simp [-Finset.singleton_product, -Finset.product_singleton]), Finset.card_union, Finset.product_inter_product]
  simp [two_mul]

attribute [local irreducible] spectralNorm

variable [SteinbergRankThree.Datum] {n k : ℕ} {s : Stage} {Y V : Set (Pt n)} {p : Fin n × Fin n} {y z : Pt n} {x : Fin (2 * n - 1) → Cl} {r B c : ℝ≥0} {f g : Pt n → Cl}

variable (p z) in
def Shtuka.coord (i : Fin (2 * n - 1)) : Cl := z.log (cross p i).1.1 (cross p i).1.2

variable (p x) in
def cone (i j : Fin n) : Cl := x ((cross p).symm ⟨(i, p.2), .inr rfl⟩) * x ((cross p).symm ⟨(p.1, j), .inl rfl⟩) / x ((cross p).symm ⟨p, .inl rfl⟩)

variable (p z x) in
def Shtuka.move : Pt n := ⟨fun i j => z.entry i j + .exp (cone p (z.coord p + x) i j - z.log i j), fun _ _ _ _ => by simp [Shtuka.log, cone]; ring⟩

variable (k Y p z r) in
structure IsDisc : Prop where
  pos : 0 < r
  lt : r < ‖z.log p.1 p.2‖₊
  small : r * (‖z.log‖₊ / ‖z.log p.1 p.2‖₊) ^ 2 * ℓ ^ (k + 2) ≤ 1
  mem (x : _) : ‖x‖₊ ≤ r → z.move p x ∈ Y

variable (p z f) in
def taylor : MvPowerSeries (Fin (2 * n - 1)) Cl := Classical.epsilon fun F => ∀ᶠ x in 𝓝 0, Sums F x (f (z.move p x))

theorem Rigid.eventually_nnnorm_lt {E : Type} [NormedAddGroup E] (o : 0 < r) : ∀ᶠ x : E in 𝓝 0, ‖x‖₊ < r := (continuous_nnnorm.tendsto 0).eventually_lt_const (by simpa)

theorem taylor_eq {F} (h : ∀ᶠ x in 𝓝 0, Sums F x (f (z.move p x))) : taylor p z f = F := by
  obtain ⟨r, o, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (h.and (Classical.epsilon_spec (p := fun F => ∀ᶠ x in 𝓝 0, Sums F x (f (z.move p x))) ⟨F, h⟩))
  lift r to ℝ≥0 using o.le
  simp only [mem_closedBall_zero_iff] at h
  ext α; simpa [(NNReal.coe_pos.1 o).ne', sub_eq_zero, taylor] using coeff_le (r := r) (B := 0) (fun x l => sums_sub (h l).2 (h l).1) (by simp) α

theorem cone_coord (h : z.log p.1 p.2 ≠ 0) : cone p (z.coord p) = z.log := by
  ext i j; simpa [cone, Shtuka.coord, div_eq_iff h] using! z.minor i p.1 p.2 j

namespace Shtuka

theorem log_move : (z.move p x).log = cone p (z.coord p + x) := by ext; simp [move, Shtuka.log]

theorem nnnorm_pivot (h : ‖x‖₊ < ‖z.log p.1 p.2‖₊) (i) : ‖z.log p.1 p.2 + x i‖₊ = ‖z.log p.1 p.2‖₊ := eq_right (by simpa using (nnnorm_le_pi_nnnorm x i).trans_lt h)

theorem coord_move (h : ‖x‖₊ < ‖z.log p.1 p.2‖₊) : (z.move p x).coord p = z.coord p + x := by
  have o := ne_of_le h.pos (nnnorm_pivot h ((cross p).symm ⟨p, .inl rfl⟩)).ge
  refine funext ((cross p).symm.surjective.forall.2 ?_)
  rintro ⟨⟨i, j⟩, (rfl : i = _) | (rfl : j = _)⟩ <;> simp [coord, log_move, cone, o]

theorem cone_sub_le (h : ‖x‖₊ < ‖z.log p.1 p.2‖₊) (i j) : ‖cone p (z.coord p + x) i j - z.log i j‖₊ ≤ ‖x‖₊ * (‖z.log‖₊ / ‖z.log p.1 p.2‖₊) ^ 2 := by
  have o := nnnorm_pos.1 h.pos
  have L (i j) := (nnnorm_le_pi_nnnorm _ j).trans (nnnorm_le_pi_nnnorm z.log i)
  have X := nnnorm_le_pi_nnnorm x
  have E {u v w a b c : Cl} (_ : w ≠ 0) (_ : w + c ≠ 0) : (u + a) * (v + b) / (w + c) - u * v / w = (a * ((v + b) * w) + b * (u * w) - c * (u * v)) / ((w + c) * w) := by field
  have M (k) {u v : Cl} (a : ‖u‖₊ ≤ ‖z.log‖₊) (b : ‖v‖₊ ≤ ‖z.log‖₊) := nnnorm_mul_le_of_le (X k) (nnnorm_mul_le_of_le a b)
  nth_rw 1 [← cone_coord o]
  simp only [cone, coord, Pi.add_apply, Equiv.apply_symm_apply]
  rw [E o (ne_of_le h.pos (nnnorm_pivot h _).ge), nnnorm_div, nnnorm_mul, nnnorm_pivot h, div_pow, sq, sq, mul_div]
  gcongr; exact sub_le (add_le (M _ (add_le (L ..) ((X _).trans (h.le.trans (L ..)))) (L ..)) (M _ (L ..) (L ..))) (M _ (L ..) (L ..))

end Shtuka

@[simp] theorem taylor_const (c : Cl) : taylor p z (fun _ => c) = .C c := taylor_eq (.of_forall fun _ => SteinbergRankThree.Half.sums_C c)

theorem Stage.apply_mem (m : f ∈ s.fns n) (h : ∀ q, zeta s.2 q z ∈ s.1) : f z ∈ s.1 :=
  have : IsGalois s.1.field Cl := .tower_top_of_isGalois ℚ_[ℓ] ..
  let ⟨c, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := s.1.field) (f z)).2 fun τ => (m fun q => (τ.commutes ⟨_, h q⟩).symm).symm; e ▸ c.2

namespace IsDisc

theorem mono (d : IsDisc k Y p z r) {j} (a : j ≤ k) (l : Y ⊆ V) (o : 0 < c) (b : c ≤ r) : IsDisc j V p z c :=
  ⟨o, b.trans_lt d.lt, le_trans (by gcongr; exact one_lt_ell.le) d.small, fun x m => l (d.mem x (m.trans b))⟩

variable (d : IsDisc s.2 Y p z r)
include d

theorem nnnorm_exp (l : ‖x‖₊ ≤ r) (i j) {a : ℚ_[ℓ]} (h : ‖a‖₊ ≤ ℓ ^ s.2) :
    ‖Roots.exp (cone p (z.coord p + x) i j - z.log i j) a - 1‖₊ ≤ min (‖x‖₊ * (‖z.log‖₊ / ‖z.log p.1 p.2‖₊) ^ 2 * ‖a‖₊) ((ℓ : ℝ≥0)⁻¹ ^ 2) := by
  have u := (mul_comm ..).trans_le (mul_le_mul_left (Shtuka.cone_sub_le (l.trans_lt d.lt) i j) ‖a‖₊)
  have v : _ ≤ (ℓ : ℝ≥0)⁻¹ ^ 2 := u.trans (by grw [l, h, inv_pow, NNReal.le_inv_iff_mul_le (by simp), mul_assoc, ← pow_add, d.small])
  exact (Roots.norm_exp (lt_of_le_of_lt v sq_lt)).trans_le (NNReal.coe_le_coe.2 (le_min u v))

theorem nnnorm_sub_le (l : ‖x‖₊ ≤ r) (i j) {a : ℚ_[ℓ]} (h : ‖a‖₊ ≤ ℓ ^ s.2) :
    ‖(z.move p x).entry i j a - z.entry i j a‖₊ ≤ ‖x‖₊ * (‖z.log‖₊ / ‖z.log p.1 p.2‖₊) ^ 2 * ‖a‖₊ :=
  (NNReal.eq (by simp [Shtuka.move, ← mul_sub_one])).trans_le (le_min_iff.1 (d.nnnorm_exp l i j h)).1

theorem conj (l : ‖y.coord p - z.coord p‖₊ ≤ r) (h : ∀ q, ‖zeta s.2 q y - zeta s.2 q z‖₊ < (ℓ : ℝ≥0)⁻¹) : s.Conj 1 (z.move p (y.coord p - z.coord p)) y := fun q => by
  have o : y.log p.1 p.2 ≠ 0 := by simpa [Shtuka.coord] using ne_of_le d.lt.pos (Shtuka.nnnorm_pivot (l.trans_lt d.lt) ((cross p).symm ⟨p, .inl rfl⟩)).ge
  refine apply_eq_of_log (y := (z.move p _).entry q.1 q.2) (by simp [Shtuka.move, cone_coord o, Shtuka.log]) ((lt_iff ?_).1 (h q))
  refine lt_of_le_of_lt (α := ℝ) (le_trans (le_of_eq ?_) (NNReal.coe_le_coe.2 (le_min_iff.1 (d.nnnorm_exp l q.1 q.2 (a := (ℓ : ℚ_[ℓ])⁻¹ ^ s.2) ?_)).2)) sq_lt
  exacts [by simp [zeta, Shtuka.move, ← mul_sub_one], by simp [← NNReal.coe_le_coe]]

omit d in
theorem poly_mem {S : Type} {Z : Set S} {z : S → Pt n} {x : S → Fin (2 * n - 1) → Cl} {A : Subalgebra s.1.int (S → Cl)} (d : ∀ u ∈ Z, IsDisc s.2 Y p (z u) r ∧ ‖x u‖₊ ≤ r)
    (X : ∀ i, (x · i) ∈ hull Z A) (L : ∀ i j, (fun u => (z u).log i j) ∈ hull Z A) (I : ∀ i, (fun u => (z u).log p.1 p.2 + x u i)⁻¹ ∈ hull Z A)
    (P : ∀ g ∈ s.polys n, (fun u => g (z u)) ∈ hull Z A) (m : g ∈ s.polys n) : (fun u => g ((z u).move p (x u))) ∈ hull Z A := by
  refine Stage.comp_mem _ m (fun _ => const_hull) fun i j a l => ?_
  have C : (fun u => cone p ((z u).coord p + x u) i j) ∈ hull Z A := by
    simp only [cone, Shtuka.coord, Pi.add_apply, Equiv.apply_symm_apply, div_eq_mul_inv]
    exact (hull Z A).mul_mem ((hull Z A).mul_mem ((hull Z A).add_mem (L _ _) (X _)) ((hull Z A).add_mem (L _ _) (X _))) (I _)
  exact near_congr (mul_mem (P _ (Stage.entry_mem_polys i j l)) (exp_mem (w := fun u => a • .exp (cone p ((z u).coord p + x u) i j - (z u).log i j))
    (near_congr (mul_mem (const_hull (s.1.algebraMap_mem a)) (sub_mem C (L i j))) (by simp [Algebra.smul_def]))
    fun u m => by rw [Roots.smul_apply, mul_one]; exact (le_min_iff.1 ((d u m).1.nnnorm_exp (d u m).2 i j l)).2)) (by simp [Shtuka.move])

variable (a : s.Analytic Y f)
include a

theorem series {u} (m : u ∈ s.1) (e : ‖u‖₊ = r) (h : ∀ q, zeta s.2 q z ∈ s.1) : (∀ α, coeff α (taylor p z f) ∈ s.1) ∧ ∀ x, ‖x‖₊ ≤ r → Sums (taylor p z f) x (f (z.move p x)) := by
  subst e
  have o := nnnorm_pos.1 d.pos
  have M := model_disc (𝕜 := s.1) (Fin (2 * n - 1)) o
  have X (i) := near_congr (g := (· i)) (mul_mem (M.le_hull (Algebra.subset_adjoin ⟨i, rfl⟩)) (const_hull m)) (by simp [o])
  have L (i j) := Stage.apply_mem (f := (·.log i j)) (fun _ _ _ c => c.log i j) h
  have P {g} := poly_mem (g := g) (z := fun _ => z) (x := id) (fun _ m => ⟨d, m⟩) X (fun i j => const_hull (L i j))
    (fun i => M.inv_mem (add_mem (const_hull (L ..)) (X i)) d.lt.pos fun _ m => (Shtuka.nnnorm_pivot (lt_of_le_of_lt m d.lt) i).ge)
    fun g m => const_hull (Stage.apply_mem (s.polynomials_le_functions m) h)
  obtain ⟨F, c, k⟩ := hull_series d.pos <| hull_mono (Algebra.adjoin_le (Set.range_subset_iff.2 fun i => Subalgebra.mul_mem _ (apply_series i) (const_series (inv_mem m)))) <|
    of_near (f := fun x => f (z.move p x)) fun ε o => let ⟨_, x, _, y, k⟩ := a ε o
      ⟨_, mul_mem (P x) (M.inv_mem (P y) one_pos fun x m => (k _ (d.mem x m)).1), fun x m => (k _ (d.mem x m)).2⟩
  exact taylor_eq ((eventually_nnnorm_lt d.pos).mono fun x l => k x l.le) ▸ ⟨c, k⟩

theorem sums (l : ‖x‖₊ ≤ r) : Sums (taylor p z f) x (f (z.move p x)) := by
  obtain ⟨u, o, l, b⟩ : ∃ u : Cl, 0 < ‖u‖₊ ∧ ‖x‖₊ ≤ ‖u‖₊ ∧ ‖u‖₊ ≤ r := by
    obtain ⟨u, o, b⟩ := SteinbergRankThree.Half.exists_nnnorm_between d.pos
    obtain ⟨i, h⟩ := Finite.exists_max fun i : Option _ => ‖i.elim u x‖₊
    exact ⟨_, o.trans_le (h none), pi_nnnorm_le_iff.2 fun i => h (some i), i.rec b.le (pi_nnnorm_le_iff.1 l)⟩
  obtain ⟨𝕜, k, m, h⟩ := ((eventually_ge_atTop s.1).and ((Coef.eventually_mem u).and (eventually_all.2 fun q => Coef.eventually_mem (zeta s.2 q z)))).exists
  exact (series (s := (𝕜, s.2)) (d.mono le_rfl le_rfl o b) (a.mono ⟨k, le_rfl⟩) m rfl h).2 x l

theorem cauchy : (∀ x, ‖x‖₊ ≤ r → ‖f (z.move p x)‖₊ ≤ B) ↔ ∀ α, ‖coeff α (taylor p z f)‖₊ * r ^ α.degree ≤ B :=
  ⟨coeff_le fun _ => d.sums a, fun h _ l => le_of_sums (d.sums a l) l h⟩

theorem coeff_mem (h : ∀ q, zeta s.2 q z ∈ s.1) (α) : coeff α (taylor p z f) ∈ s.1 :=
  let ⟨N, l⟩ := NNReal.exists_pow_lt_of_lt_one d.pos inv_ell_lt
  ((d.mono le_rfl le_rfl (pow_pos inv_ell_pos N) l.le).series a (pow_mem (natCast_mem _ ℓ) N) (by simp) h).1 α

end IsDisc

theorem Rigid.Inside.eventually_small (h : Inside Y) (o : 0 < c) (K) (e : 0 < B) :
    ∀ᶠ r in 𝓝[>] 0, ∀ z ∈ Y, ∀ p : Fin n × Fin n, c ≤ ‖z.log p.1 p.2‖₊ → r * (‖z.log‖₊ / ‖z.log p.1 p.2‖₊) ^ 2 * K ≤ B := by
  choose C b using fun p : _ × _ => (h.analytic_log ⊥ p.1 p.2).exists_le
  obtain ⟨M, l⟩ := Finite.exists_le C
  refine nhdsWithin_le_nhds ((((tendsto_id.mul_const ((M / c) ^ 2)).mul_const K).eventually_le_const (u := B) (by simpa)).mono fun r k z m p u => le_trans ?_ k)
  gcongr; exacts [le_rfl, pi_nnnorm_le_iff.2 fun i => pi_nnnorm_le_iff.2 fun j => (b (i, j) z m).trans (l _)]

theorem Rigid.Inside.eventually_isDisc (h : Inside Y) (k) (o : 0 < c) : ∀ᶠ r in 𝓝[>] 0, ∀ z ∈ Y, ∀ p : Fin n × Fin n, c ≤ ‖z.log p.1 p.2‖₊ → IsDisc k .univ p z r := by
  filter_upwards [Ioo_mem_nhdsGT o, h.eventually_small o (ℓ ^ (k + 2)) one_pos] with r a b z m p l using ⟨a.1, a.2.trans_le l, b z m p l, by simp⟩

theorem Rigid.Inside.eventually_move (h : Inside Y) (o : 0 < c) (m : g ∈ s.polys n) (e : 0 < B) :
    ∀ᶠ r in 𝓝[>] 0, ∀ z ∈ Y, ∀ p : Fin n × Fin n, c ≤ ‖z.log p.1 p.2‖₊ → ∀ x, ‖x‖₊ ≤ r → ‖g (z.move p x) - g z‖₊ ≤ B := by
  induction m using Algebra.adjoin_induction generalizing B with
  | mem _ m =>
    obtain ⟨i, j, a, l : ‖a‖₊ ≤ ℓ ^ s.2, rfl⟩ := m
    filter_upwards [h.eventually_isDisc s.2 o, h.eventually_small o ‖a‖₊ e] with r d b z m p k x u
    grw [(d z m p k).nnnorm_sub_le u i j l, u, b z m p k]
  | algebraMap a => exact .of_forall fun _ _ _ _ _ _ _ => show ‖a.1 - a.1‖₊ ≤ B by simp
  | add _ _ _ _ a b => filter_upwards [a e, b e] with r a b z m p k x u using by simpa [add_sub_add_comm] using add_le (a z m p k x u) (b z m p k x u)
  | mul f g i j a b =>
    obtain ⟨⟨M, P, F⟩, N, Q, G⟩ := And.intro (Stage.polys_bdd i) (Stage.polys_bdd j)
    filter_upwards [a (div_pos e Q), b (div_pos e P)] with r a b z m p k x u
    refine tri (b := f z * g (z.move p x)) ?_ ?_
    · grw [Pi.mul_apply, ← sub_mul, nnnorm_mul, a z m p k x u, G _ trivial, div_mul_cancel₀ _ Q.ne']
    · grw [Pi.mul_apply, ← mul_sub, nnnorm_mul, b z m p k x u, F _ trivial, mul_div_cancel₀ _ P.ne']

variable [NeZero n]

theorem Bounded.exists_pivot (h : Bounded Y) : ∃ c > 0, ∀ z ∈ Y, ∃ p : Fin n × Fin n, ‖z.log p.1 p.2‖₊ = ‖z.log‖₊ ∧ c ≤ ‖z.log p.1 p.2‖₊ := by
  obtain ⟨C, o, b⟩ := h.exists_height
  obtain ⟨D, q, k⟩ := Shtuka.nnnorm_log_base_le Cl n o
  obtain ⟨_, -, c, o, h⟩ := h
  lift c to ℝ≥0 using o.le
  refine ⟨c / D, div_pos o q, fun z m => (Finite.exists_max fun p : Fin n × Fin n => ‖z.log p.1 p.2‖₊).imp fun p l => ?_⟩
  have l : ‖z.log‖₊ ≤ _ := pi_nnnorm_le_iff.2 fun i => pi_nnnorm_le_iff.2 fun j => l (i, j)
  exact ⟨l.antisymm' ((nnnorm_le_pi_nnnorm ..).trans (nnnorm_le_pi_nnnorm z.log _)), ((div_le_iff₀' q).2 (le_trans (h z m).2 (k z (b z m)))).trans l⟩

theorem Affinoid.eventually_isDisc (h : Affinoid Y) (k : ℕ) {c : ℝ≥0} (o : 0 < c) :
    ∀ᶠ r in 𝓝[>] 0, ∀ z ∈ Y, ∀ p : Fin n × Fin n, c ≤ ‖z.log p.1 p.2‖₊ → IsDisc k Y p z r := by
  obtain ⟨B, s, d, a, t, b, rfl⟩ := h
  filter_upwards [B.inside.eventually_isDisc k o, B.inside.eventually_move o a inv_ell_pos, t.eventually_all.2 fun g m => B.inside.eventually_move o (b g m) one_pos]
    with r D a b z m p l
  refine { D z m p l with mem := fun x u => ?_ }
  rw [Set.mem_ofPred_eq, eq_right ((a z m p l x u).trans_lt (inv_ell_lt.trans_le m.1))]
  exact ⟨m.1, fun g i => (le_iff ((b g i z m p l x u).trans m.1)).2 (m.2 g i)⟩

end SteinbergForms.Leaf
