import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitClassesOfZeros.Main
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.LimitPlace
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.TwistedDifferences
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitClassesOfZeros.AutomorphismPairs
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Defs
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Statement

namespace AbsoluteGrothendieck.W82.Ls
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem two_le_prime_atEveryPrime (X : CtxAtEveryPrime p) : 2 ≤ p := by
  have h1 := (Fact.out : p.Prime).two_le
  have h2 : 2 ≤ p := X.hyp.1.1
  omega

theorem beta_scaled_eq_sum_atEveryPrime {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} {zn : ℕ → PtAtEveryPrime M} {e : ℕ → Fin (M.d + 1) → ℕ} (hs : SclAtEveryPrime z zn e) (N : ℕ)
    (a : M.B) : (onAtEveryPrime z (zn N)).β a = ∑ j, z.G.θ j * ((p : z.G.CC) ^ e N j * z.G.io (form (z.c j) a)) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  change z.G.θ j * z.G.io (form ((zn N).c j) a) = _
  rw [hs N j, form_smul_left₄, map_mul, map_pow, map_natCast]

theorem beta_lim_atEveryPrime {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} {zn : ℕ → PtAtEveryPrime M} {e : ℕ → Fin (M.d + 1) → ℕ} (hs : SclAtEveryPrime z zn e)
    {J : Finset (Fin (M.d + 1))} {𝒰 : Ultrafilter ℕ} (hJ : Shr 𝒰 (J : Set (Fin (M.d + 1))) e) {a : ℕ → M.B} {a0 : M.B}
    (ha : Tendsto a 𝒰 (𝓝 a0)) :
    Tendsto (fun N => ((onAtEveryPrime z (zn N)).β (a N) : z.G.CC)) 𝒰 (𝓝 (∑ j ∈ J, z.G.θ j * z.G.io (form (z.c j) a0))) := by
  classical
  have h1 : ∑ j ∈ J, z.G.θ j * z.G.io (form (z.c j) a0) =
      ∑ j, z.G.θ j * ((if j ∈ J then 1 else 0) * z.G.io (form (z.c j) a0)) := by
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp only [beta_scaled_eq_sum_atEveryPrime hs, h1]
  refine tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (Tendsto.mul ?_
    ((((continuous_gaussField_io z.G).comp (continuous_form₂ (z.c j))).tendsto a0).comp ha))
  split_ifs with hj
  · simp only [(hJ j).1 hj, pow_zero]
    exact tendsto_const_nhds
  · refine (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_).comp ((hJ j).2 hj)
    rw [z.G.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

end

end AbsoluteGrothendieck.W82.Ls
