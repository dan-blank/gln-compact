import GaussianModel.QuaternionForms.Length.Matrix.Law.Additivity

noncomputable section
namespace QuaternionForms.Mx
open GaussianFoundations.Laurent Function Matrix Filter Topology MulOpposite
open Fintype (card)
open scoped ENNReal

open MatrixLaw

variable {E E' K R ι κ μ ι' κ' : Type} [VField E] [VField E'] [OpField K] [NRing R] [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']
  {β α : Type*} [MulAction 𝔖 β] {z : β} {s r t : ℝ}
  {l : Filter α} {f f' : α → Matrix ι κ E} {a a' : Matrix ι κ E} {g : α → Matrix κ μ E} {b : Matrix κ μ E}

theorem tendstoM_iff_rks : Mx.TendstoM f l a ↔ ∀ s, Tendsto (fun n => Mx.rks s (f n - a)) l (𝓝 0) :=
  ⟨fun h s => squeeze_zero (by simp) (fun _ => rks_le_sum ..) (by simpa using tendsto_finsetSum .univ fun i _ => tendsto_finsetSum .univ fun j _ => h i j s),
    fun h i j s => squeeze_zero (by simp) (fun n => rks_entry_le s (f n - a) i j) (h s)⟩

theorem MatrixLaw.tendstoM_tr (h : Mx.TendstoM f l a) (n : ℕ) [Fits (Fin (n + 1)) ι] [Fits (Fin (n + 1)) κ] : TendstoM (fun i => tr n (f i)) l (tr n a) := fun s => by
  simpa [rks_tr n, tr_sub, Nat.cast_add_one_ne_zero] using (tendstoM_iff_rks.1 h s).div_const (n + 1 : ℝ)

theorem TendstoM.add (h : Mx.TendstoM f l a) (k : Mx.TendstoM f' l a') : Mx.TendstoM (fun n => f n + f' n) l (a + a') := fun i j => (h i j).add (k i j)
theorem TendstoM.sub (h : Mx.TendstoM f l a) (k : Mx.TendstoM f' l a') : Mx.TendstoM (fun n => f n - f' n) l (a - a') := fun i j => (h i j).sub (k i j)
theorem TendstoM.mul (h : Mx.TendstoM f l a) (k : Mx.TendstoM g l b) : Mx.TendstoM (fun n => f n * g n) l (a * b) :=
  fun i j => QuaternionForms.TendstoM.sum fun m _ => (h i m).mul (k m j)

theorem TendstoM.rks (h : Mx.TendstoM f l a) (s : ℝ) : Tendsto (fun n => Mx.rks s (f n)) l (𝓝 (Mx.rks s a)) := by
  obtain ⟨n, _, _, -⟩ := exists_fits ι κ κ
  simpa [rks_tr n] using ((tendstoM_tr h n).rks s).const_mul (n + 1 : ℝ)

theorem TendstoM.lenTo (h : Mx.TendstoM f l a) (s : ℝ) : Tendsto (fun n => Mx.lenTo s (f n)) l (𝓝 (Mx.lenTo s a)) := by
  obtain p | p := le_total s 0
  · simp [lenTo_of_nonpos p, tendsto_const_nhds]
  exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (by simp) (fun _ => abs_lenTo_sub_le p ..) (by simpa using (tendstoM_iff_rks.1 h s).const_mul s))

theorem TendstoM.rk_le [l.NeBot] (h : Mx.TendstoM f l a) (k : ∀ᶠ n in l, rk (f n) ≤ r) : rk a ≤ r :=
  le_of_tendsto' (tendsto_rks_atTop a) fun s => le_of_tendsto (h.rks s) (k.mono fun _ => (rks_le_rk ..).trans)

theorem TendstoM.len_le (h : Mx.TendstoM f l a) : Mx.len a ≤ liminf (fun n => Mx.len (f n)) l := by
  obtain rfl | _ := l.eq_or_neBot
  · simp
  exact le_of_tendsto' (tendsto_lenTo a) fun s => (ENNReal.tendsto_ofReal (h.lenTo s)).liminf_eq.ge.trans (liminf_le_liminf (.of_forall fun _ => lenTo_le_len ..))

theorem TendstoMean.add (h : Mx.TendstoMean f l a) (k : Mx.TendstoMean f' l a') : Mx.TendstoMean (fun n => f n + f' n) l (a + a') :=
  fun i j => (h i j).add (k i j)
theorem TendstoMean.sub (h : Mx.TendstoMean f l a) (k : Mx.TendstoMean f' l a') : Mx.TendstoMean (fun n => f n - f' n) l (a - a') :=
  fun i j => (h i j).sub (k i j)

theorem TendstoMean.mul (h : Mx.TendstoMean f l a) (k : Mx.TendstoMean g l b) (p : Mx.pole a ≠ ∞) (q : Mx.pole b ≠ ∞) :
    Mx.TendstoMean (fun n => f n * g n) l (a * b) := fun i j s => by
  simp only [mul_apply, ← Finset.sum_sub_distrib]
  exact tendsto_nhds_bot_mono' (by simpa using tendsto_finsetSum .univ fun m _ => (h i m).mul (k m j) (poleAt_ne_top.1 p _ _) (poleAt_ne_top.1 q _ _) s)
    fun _ => QuaternionForms.poleAt_sum_le ..

end QuaternionForms.Mx
