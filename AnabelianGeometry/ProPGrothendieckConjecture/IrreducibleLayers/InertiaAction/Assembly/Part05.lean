import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.CuspNormalizer

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Multiplicative AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension Up)
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {X : HyperbolicMarkedExtension p g n}
section
variable (cc : MarkedExtensions₂.SurfaceGroupCuspidalElements) (U : Up X)
include cc
theorem mem_movingCuspNormalizer_iff {x : U.E} : x ∈ MovingCuspNormalizer U ↔ ∀ s, KernelConj U.A.N x (U.A.N.S.c (Fin.last n) (ofAdd s)) = U.A.N.S.c (Fin.last n) (ofAdd (X.χ (X.M.π (U.A.N.π x)) * s)) := by
  have a : ∀ {x : U.E}, (∀ s, KernelConj U.A.N x (U.A.N.S.c (Fin.last n) (ofAdd s)) = U.A.N.S.c (Fin.last n) (ofAdd (X.χ (X.M.π (U.A.N.π x)) * s))) → x ∈ MovingCuspNormalizer U := fun {x} h =>
    Subgroup.mem_set_normalizer_iff.2 fun y => ⟨by rintro ⟨s, rfl⟩; exact ⟨_, (congrArg _ (h s.toAdd).symm).trans (j_kernelConj _ _ _)⟩, fun ⟨s, e⟩ => ⟨ofAdd ((X.χ (X.M.π (U.A.N.π x)))⁻¹.1 * s.toAdd), by
      refine (MulAut.conj x).injective (((j_kernelConj _ _ _).symm.trans (congrArg _ (h _))).trans ?_)
      rwa [Units.mul_inv_cancel_left]⟩⟩
  refine ⟨fun h s => ?_, a⟩
  obtain ⟨e, ⟨-, m⟩, o⟩ := exists_mem_subgroupD_proj_eq U.A (U.A.N.π x)
  obtain ⟨q, k⟩ := (U.A.N.ex (x * e⁻¹)).1 (by simp [o])
  obtain ⟨t, w⟩ := (Subgroup.mem_set_normalizer_iff.1 (show U.A.N.j q ∈ MovingCuspNormalizer U from k ▸ mul_mem h (inv_mem (a m))) _).1 ⟨ofAdd 1, rfl⟩
  obtain ⟨-, -, u, rfl⟩ := (cc p g _ _ U.A.N.S U.fo.hy).2.2.1 (Fin.last n) _ (ofAdd 1) t q (by simp) (U.A.N.inj (by simpa using w.symm))
  rw [← o, eq_mul_of_mul_inv_eq k.symm, map_mul, MulAut.mul_apply, m, kernelConj_j_eq_conj, MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul, mul_inv_cancel_comm]; rfl
theorem movingCuspNormalizer_profinite : Pf (MovingCuspNormalizer U) :=
  have : IsClosed (MovingCuspNormalizer U : Set U.E) := by
    rw [show (MovingCuspNormalizer U : Set U.E) = {x | _} from Set.ext fun x => mem_movingCuspNormalizer_iff cc U, Set.ofPred_forall]
    exact isClosed_iInter fun s => isClosed_eq (continuous_kernelConj_apply _ continuous_id continuous_const) ((U.A.N.S.c _).continuous.comp (continuous_ofAdd.comp
      ((Units.continuous_val.comp (U.fo.ct.comp U.A.N.π.continuous)).mul continuous_const)))
  haveI := isCompact_iff_compactSpace.1 this.isCompact
  {}
theorem movingCuspNormalizer_surjective (x : X.E) : ∃ e : MovingCuspNormalizer U, U.A.N.π e = x := (exists_mem_subgroupD_proj_eq U.A x).elim fun e h => ⟨⟨e, (mem_movingCuspNormalizer_iff cc U).2 h.1.2⟩, h.2⟩
theorem last_cusp_mem_movingCuspNormalizer (s) : U.A.N.j (U.A.N.S.c (Fin.last n) s) ∈ MovingCuspNormalizer U := (mem_movingCuspNormalizer_iff cc U).2 fun t => by
  rw [kernelConj_j_eq_conj, Mx_proj_comp_j, MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul, mul_inv_cancel_comm]; simp
theorem eq_last_cusp_of_mem_movingCuspNormalizer_ker {x : U.E} (h : x ∈ MovingCuspNormalizer U) (o : U.A.N.π x = 1) : ∃ s, U.A.N.j (U.A.N.S.c (Fin.last n) s) = x := by
  obtain ⟨q, rfl⟩ := (U.A.N.ex x).1 o
  have := (mem_movingCuspNormalizer_iff cc U).1 h 1
  rw [kernelConj_j_eq_conj] at this
  obtain ⟨-, -, u, rfl⟩ := (cc p g _ _ U.A.N.S U.fo.hy).2.2.1 _ _ _ _ q (by simp) this
  exact ⟨u, rfl⟩
end
end ProPGrothendieck.IR.J2
