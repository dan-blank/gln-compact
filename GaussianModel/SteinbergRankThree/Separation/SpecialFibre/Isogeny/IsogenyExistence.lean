import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Isogeny.Defs
import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Basic.CellPackings

noncomputable section
namespace SteinbergRankThree.Separation.Isogeny
open GaussianFoundations GaussianFoundations.Motives Filter Topology

variable [Datum] {x : Special} {y y' : CMPoint} {a b g h γ γ' : Gt}

theorem fixed_iff : a • g • x.point = g • x.point ↔ ∃ f : x.F, a.1.1 = g.1.1 * addr (x.incl f) * g.1⁻¹.1 := by
  rw [← inv_smul_eq_iff, smul_smul, smul_smul, Special.smul_point_eq_iff]
  refine ⟨fun ⟨δ, m, e⟩ => (x.exists_incl m).imp fun f k => ?_, fun ⟨f, e⟩ => ⟨.mk0 (x.incl f) fun z => ?_, by simp, ?_⟩⟩
  · rw [k, ← val_unitAddr, ← val_toGt, e]; simp [mul_assoc]
  · exact a.1.ne_zero (by simp only [e, z, map_zero, mul_zero, zero_mul])
  · ext; simp [e, mul_assoc]

def scalar : Eˣ →* Gt := toGt.comp (Units.map (algebraMap E D).toMonoidHom)

theorem val_scalar (c) : (scalar c).1.1 = algebraMap Scal _ (algebraMap E _ c.1) := Alg.of_algebraMap c.1

@[simp] theorem scalar_smul (c) (y : CMPoint) : scalar c • y = y := by
  obtain ⟨g, x, rfl⟩ := y.exists_eq
  exact fixed_iff.2 ⟨algebraMap E _ c, by rw [x.incl.commutes, Alg.of_algebraMap, ← Algebra.commutes, Units.mul_inv_cancel_right, val_scalar]⟩

theorem realMat_eq_iff {u v : Addr} : realMat u = realMat v ↔ Addr.realUnit • u = Addr.realUnit • v := by
  rw [← sub_eq_zero, ← map_sub, realMat_eq_zero, Addr.mem_finite, smul_sub, sub_eq_zero]

theorem notMem_bot {f} (e : γ.1.1 = g.1.1 * addr (x.incl f) * g.1⁻¹.1) (n : ∀ c, γ.1.1 ≠ algebraMap Scal _ c) : x.incl f ∉ (⊥ : Subalgebra E D) := fun m =>
  have ⟨c, k⟩ := Algebra.mem_bot.1 m
  n _ (by rw [e, ← k, Alg.of_algebraMap, ← Algebra.commutes, Units.mul_inv_cancel_right])

theorem exists_conj {δ δ' : D} {μ : Addrˣ} (e : realMat (addr δ * μ.1) = realMat (μ.1 * addr δ')) : ∃ c : Dˣ, δ * c = c * δ' := by
  by_contra n
  let f := LinearEquiv.ofInjectiveEndo (LinearMap.mulLeft E δ - .mulRight E δ') <| (injective_iff_map_eq_zero _).2 fun c h =>
    by_contra fun z => n ⟨.mk0 c z, sub_eq_zero.1 h⟩
  obtain ⟨F, c, k⟩ := Special.extend_algebra f.symm.toLinearMap
  have h (u) : F (addr δ * u - u * addr δ') = u := denseRange_addr.induction_on u (isClosed_eq (by fun_prop) continuous_id) fun d => by
    rw [← map_mul, ← map_mul, ← map_sub, k]; exact congrArg addr (f.symm_apply_apply d)
  refine (μ.isUnit.map realMat).ne_zero (realMat_eq_zero.2 (Addr.mem_finite.2 ?_))
  rw [← h (_ • _), mul_smul_comm, smul_mul_assoc, realMat_eq_iff.1 e]; simpa using h 0

variable {p : ℕ} [Fact p.Prime] {s : Split ℚ_[p]} {ι : Qbar →+* PadicAlgCl p}

theorem exists_isogeny (o : y.Ordinary ι s) (o' : y'.Ordinary ι s) (f : γ • y = y) (f' : γ' • y' = y') (n : ∀ c, γ.1.1 ≠ algebraMap Scal _ c) {μ : Addrˣ}
    (r : realMat (γ.1.1 * μ.1) = realMat (μ.1 * γ'.1.1)) (d : ((s.mat γ'.1.1 0 0 • 1 - s.mat γ.1.1).submatrix Fin.succ Fin.succ).det ≠ 0) :
    ∃ h : Gt, h • y' = y ∧ γ.1.1 * h.1.1 = h.1.1 * γ'.1.1 := by
  obtain ⟨g, x, rfl, o⟩ := o
  obtain ⟨g', x', rfl, o'⟩ := o'
  obtain ⟨a, e⟩ := fixed_iff.1 f
  obtain ⟨a', e'⟩ := fixed_iff.1 f'
  replace o := o a; replace o' := o' a'
  rw [← e] at o; rw [← e'] at o'
  obtain ⟨c, k⟩ := exists_conj (δ := x.incl a) (δ' := x'.incl a') (μ := g.1⁻¹ * μ * g'.1) <| by
    have := congrArg (realMat g.1⁻¹.1 * · * realMat g'.1.1) r
    simpa only [← map_mul, e, e', Units.val_mul, mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one] using this
  let h := g * toGt c * g'⁻¹
  have q : γ.1.1 * h.1.1 = h.1.1 * γ'.1.1 := by simpa [h, e, e', mul_assoc] using congrArg (g.1.1 * addr · * g'.1⁻¹.1) k
  have v : s.mat γ'.1.1 0 0 = s.mat γ.1.1 0 0 := by
    have b {m : M3 ℚ_[p]} (h : Commute m (.single 0 0 1)) (t) : (t • 1 - m).det = (t - m 0 0) * ((t • 1 - m).submatrix Fin.succ Fin.succ).det := by
      rw [Matrix.det_succ_row_zero]; simp [Fin.sum_univ_three, Special.commute_single_iff.1 h]
    have k (t : ℚ_[p]) : (t • 1 - s.mat γ.1.1).det = (t • 1 - s.mat γ'.1.1).det := (s.glAt h.1).det_ne_zero |> mul_right_cancel₀ <| by
      rw [← Matrix.det_mul, mul_comm, ← Matrix.det_mul, s.val_glAt, sub_mul, mul_sub, ← map_mul, q]; simp
    simpa only [b o.1, b o'.1, sub_self, zero_mul, mul_eq_zero, d, or_false, sub_eq_zero] using k (s.mat γ'.1.1 0 0)
  have : c • x' = x := ((x.inert_incl (notMem_bot e n)).existsUnique_special (x.eval₂_poly a)).unique
    ⟨x'.conj c a', by rw [Special.incl_conj, ← k, Units.mul_inv_cancel_right], ι.injective (by rw [Special.emb_conj, o.2, o'.2, v])⟩ ⟨a, rfl, rfl⟩
  exact ⟨h, by simp only [h, mul_smul, inv_smul_smul, ← Special.point_smul, this], q⟩

end SteinbergRankThree.Separation.Isogeny
