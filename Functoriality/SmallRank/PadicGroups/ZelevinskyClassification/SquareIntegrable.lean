import Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.SupercuspidalParameters
import Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.Segments
import Functoriality.SmallRank.LFunctions.LandauLemma.ConjugateParameter
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.ZelevinskyClassification
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB PiTensorProduct
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac hiding act AA
open SymmetricPowerDeduction.Loc
open WeilDeligneTheory hiding shift
open CM (good_iso)
open LocalHarmonicAnalysis.SquareIntegrableExponents (HasCentralExponent HasInvariantEigenfunctional S exists_QE_norm_eq_of_radGL_le exists_isModulus_unipotent_torus norm_sq_lt_of_QE_of_not_cen modulusExponent_eq_of_refines)
variable {x : Pt} {n : ℕ} {β : Blocks n} {σ : ∀ i, Rp (GLv (β.B i) x.v)}
theorem sq_pos (δ : SqInt x.v (Fin n)) (E : Emb (ParabolicInducedSpace β σ 0) (AutomorphicComparison.squareIntegrableRep δ)) {e : Fin β.r → ℝ}
    (h : ∀ i, HasCentralExponent (σ i) (Fintype.card (β.B i) * e i)) (i0 : Fin β.r) (h0 : ∀ i, i0 ≤ i) {i} (hi : i ≠ i0) : 0 < e i0 := by
  have g := AutomorphicComparison.sq_good δ
  obtain ⟨a0, rfl⟩ := β.surj i0
  obtain ⟨a1, rfl⟩ := β.surj i
  let κ : Fin n → ℤ := fun a => if β.blk a = β.blk a0 then 1 else 0
  have rf : ∀ a b, κ a < κ b → mu β a < mu β b := fun a b => by
    have := h0 (β.blk a); simp only [κ, mu, Fin.ext_iff, Fin.le_def] at *; split_ifs <;> omega
  obtain ⟨q, q0, hq⟩ := (emb_fr g).1 E
  obtain ⟨w, c, d⟩ := exists_QE_norm_eq_of_radGL_le (κ := κ) (x := κ) q0 hq h (fun a b e => by simp only [κ, e])
    fun u hu => mem_unipotentRadicalGL.2 fun a b e => mem_unipotentRadicalGL.1 hu a b (not_lt.1 fun k => (rf _ _ k).not_ge e)
  obtain ⟨c0, c1, c2⟩ := exists_isModulus_unipotent_torus (v := x.v) κ κ
  have := norm_sq_lt_of_QE_of_not_cen (glD x.v _) (normalizedHaar _ (IntegralGLSubgroup x.v (Fin n))) δ.smooth δ.irr δ.ip δ.ip_pos δ.ip_inv (S := {g | ‖g.val.det‖ = 1}) (fun g hg => by
    have := (glD x.v _).blockNorm_eq_one_of_mem (p := fun _ => True) (fun _ _ _ => Iff.rfl) hg
    rwa [JD.bn, show (glD x.v _).bm (fun _ => True) g = g.val.submatrix (Equiv.subtypeUnivEquiv fun _ => trivial)
      (Equiv.subtypeUnivEquiv fun _ => trivial) from rfl, det_submatrix_equiv_self] at this)
    (fun y => δ.sq y y) trivial (fun c => by simpa [κ, hi] using c a0 a1 trivial) c2 (LocalHarmonicAnalysis.SquareIntegrableExponents.gl_t (v := x.v) κ ▸ c)
  rw [d, c1, modulusExponent_eq_of_refines rf fun _ _ => id, ← Real.rpow_natCast, ← Real.rpow_mul (residueCard_pos₃ x.v).le,
    Real.rpow_lt_rpow_left_iff (one_lt_residueCard₇ x.v)] at this
  refine not_le.1 fun k => ?_
  have : ∑ a, κ a * e (β.blk a) ≤ 0 := Finset.sum_nonpos fun a _ => by simp only [κ]; split_ifs with c <;> simp [c, k]
  push_cast at *; linarith
theorem sq_dual (δ : SqInt x.v (Fin n)) : ∃ δ' : SqInt x.v (Fin n), IsDual (AutomorphicComparison.squareIntegrableRep δ) (AutomorphicComparison.squareIntegrableRep δ') := by
  have g := (Ex.isComplexConjugateRep_conj (AutomorphicComparison.squareIntegrableRep δ)).good (AutomorphicComparison.sq_good δ)
  let B : δ.V →ₗ[ℂ] Ex.ConjugateModule δ.V →ₗ[ℂ] ℂ := (δ.ip.comp (Ex.ofC δ.V)).flip
  refine ⟨⟨Ex.ConjugateModule δ.V, _, g.1, g.2, B.comp (Ex.ofC δ.V), fun y hy => δ.ip_pos y hy, fun y z => δ.ip_symm z y,
    fun k y z => δ.ip_inv k z y, fun y z => ?_⟩, B, fun z => ?_, fun k y z => δ.ip_inv k z y⟩
  · refine lt_of_eq_of_lt (lintegral_congr fun k => congrArg (· ^ 2) ?_) (δ.sq y z)
    show ‖δ.ip (δ.π k z) y‖ₑ = _
    rw [δ.ip_symm, ← ofReal_norm_eq_enorm, Complex.norm_conj, ofReal_norm_eq_enorm]
  · obtain ⟨y, hy⟩ := @exists_ne _ δ.irr.1 0
    exact (δ.ip_pos y hy).ne' (congrArg Complex.re (LinearMap.congr_fun (LinearMap.congr_fun z y) y))
theorem continuousLocalEmbedding_of {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : Rp (GLv ι x.v)} {e} (h : LocalHarmonicAnalysis.BernsteinZelevinskyTheory.IsCentralExponent ρ e) : HasCentralExponent ρ e := fun m =>
  let ⟨ω, a, b⟩ := h m; ⟨ω, LinearMap.ext a, b⟩
end AutomorphicRepresentationsGL.ZelevinskyClassification
