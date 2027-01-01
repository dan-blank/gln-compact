import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitClassesOfZeros.StabiliserIndex
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.LimitPlace

namespace AbsoluteGrothendieck.W82.Ls
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X}

theorem three_le_prime (X : Ctx p) : 3 ≤ p := by
  have h1 := (Fact.out : p.Prime).two_le
  have h2 : p ≠ 2 := X.hyp.1.1
  omega

theorem form_smul_left₄ {h : ℕ} (t : ℂ_[p]) (c : Fin h → ℂ_[p]) (a : Fin h → ℤ_[p]) : form (t • c) a = t * form c a := by
  simp only [form, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem beta_scaled_eq_sum {M : Mod X} {z : Pt M} {zn : ℕ → Pt M} {e : ℕ → Fin (M.d + 1) → ℕ} (hs : Scl z zn e) (N : ℕ)
    (a : M.B) : (on z (zn N)).β a = ∑ j, z.G.θ j * ((p : z.G.CC) ^ e N j * z.G.io (form (z.c j) a)) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  change z.G.θ j * z.G.io (form ((zn N).c j) a) = _
  rw [hs N j, form_smul_left₄, map_mul, map_pow, map_natCast]

theorem beta_lim {M : Mod X} {z : Pt M} {zn : ℕ → Pt M} {e : ℕ → Fin (M.d + 1) → ℕ} (hs : Scl z zn e)
    {J : Finset (Fin (M.d + 1))} {𝒰 : Ultrafilter ℕ} (hJ : Shr 𝒰 (J : Set (Fin (M.d + 1))) e) {a : ℕ → M.B} {a0 : M.B}
    (ha : Tendsto a 𝒰 (𝓝 a0)) :
    Tendsto (fun N => ((on z (zn N)).β (a N) : z.G.CC)) 𝒰 (𝓝 (∑ j ∈ J, z.G.θ j * z.G.io (form (z.c j) a0))) := by
  classical
  have h1 : ∑ j ∈ J, z.G.θ j * z.G.io (form (z.c j) a0) =
      ∑ j, z.G.θ j * ((if j ∈ J then 1 else 0) * z.G.io (form (z.c j) a0)) := by
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp only [beta_scaled_eq_sum hs, h1]
  refine tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (Tendsto.mul ?_
    ((((continuous_gaussField_io z.G).comp (continuous_form₂ (z.c j))).tendsto a0).comp ha))
  split_ifs with hj
  · simp only [(hJ j).1 hj, pow_zero]
    exact tendsto_const_nhds
  · refine (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_).comp ((hJ j).2 hj)
    rw [z.G.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem twisted_sub_sum_theta_eq_neg_sum {n : ℕ} (G : GaussField₂ p n) {σ : RingAut G.CC} {u : padicAbsGaloisGroup p} (h : G.IsIsometricAutomorphismOver σ u) (J : Finset (Fin n))
    (a : Fin n → ℂ_[p]) : G.io (chi p u) * σ (∑ j ∈ J, G.θ j * G.io (a j)) - ∑ j ∈ J, G.θ j * G.io (a j) =
      - ∑ j ∈ J, G.θ j * G.io (a j - chi p u * u • a j) := by
  simp only [map_sum, map_mul, h.2.1, h.2.2, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib,
    map_sub]
  exact Finset.sum_congr rfl fun j _ => by ring

end
end AbsoluteGrothendieck.W82.Ls
