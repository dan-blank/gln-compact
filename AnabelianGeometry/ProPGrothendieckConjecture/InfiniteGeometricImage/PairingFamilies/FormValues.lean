import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.TowerWeights
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.PolynomialDegree
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.WreathProduct
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.MatrixLogarithm.SubfieldBasis
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FormOfFamily
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.CommutingElements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.CanonicalSubgroupNorm
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.LocalToGlobal
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.Steps.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.Walls

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.SO.C ProPGrothendieck.SurfaceActionWeightCriterion Multiplicative Polynomial
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
variable {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U O : Subgroup Y.Q}
theorem continuous_padicInt_toZMod₂ : Continuous (PadicInt.toZMod (p := p)) := V.isLocallyConstant_toZMod₄.continuous
theorem exists_padicInt_lift_of_zmod_character₂ (o : IsOpen (U : Set Y.Q)) (χ : U →* Multiplicative (ZMod p)) (c : Continuous χ) : ∃ L : Y.Q → ℤ_[p], IsZeroExtendedHom U L ∧ ∀ y : U, PadicInt.toZMod (L y) = (χ y).toAdd := by
  classical
  obtain ⟨h, x, l, s, b⟩ := exists_surface_generators_dual_basis Y o
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen o).isCompact
  have a : IsZeroExtendedHom U (∑ i, ((χ (x i)).toAdd.val : ℤ_[p]) • l i) := Ho_of_mem_span (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (b.1 i).1))
  obtain ⟨F, e⟩ := exists_monoidHom_eq_form a
  refine ⟨_, a, fun y => ?_⟩
  rw [e]
  refine congrArg toAdd (SurfaceGroupOuterActions.M.mk_dense (fun N n _ => ?_) s (((PadicInt.toZMod (p := p)).toAddMonoidHom.toMultiplicative.comp F).eqLocus χ)
    (isClosed_eq (f := fun y : U => PadicInt.toZMod (F y).toAdd) (g := fun y : U => (χ y).toAdd) ((continuous_padicInt_toZMod₂.comp (a.1.comp continuous_subtype_val)).congr fun y => congrArg PadicInt.toZMod (e y)) c) (fun j => ?_) y)
  · obtain ⟨j, w⟩ := Y.pro ⟨N.map U.subtype, o.isOpenMap_subtype_val _ n⟩
    exact ((Nat.dvd_prime_pow hp.1).1 (Dvd.intro _ ((Subgroup.index_map_subtype N).symm.trans w))).imp fun _ => And.right
  · rw [Sum.elim_comp_inl_inr]
    change PadicInt.toZMod (F (x j)).toAdd = (χ (x j)).toAdd
    rw [← e]
    simp [show ∀ i, l i (x j) = _ from fun i => (b.1 i).2.2 j]
theorem exists_zmod_hom_eq_one_ne_one_of_closure_pair {P : Type} [Group P] [Finite P] (h : IsPGroup p P) {a b : P} (n : ¬ Commute a b) {A : Subgroup P} (e : A = .closure {a, b}) (u : a ∈ A) (v : b ∈ A) :
    ∃ f : A →* Multiplicative (ZMod p), f ⟨a, u⟩ = 1 ∧ f ⟨b, v⟩ ≠ 1 := by
  obtain ⟨f, s, l⟩ := exists_surjective_zmod_le_ker_of_isPGroup (h.to_subgroup A) (H := (Subgroup.zpowers a).subgroupOf A) fun o => by
    obtain ⟨i, w⟩ := o.ge (Subgroup.mem_top ⟨b, v⟩)
    exact n ((show a ^ i = b from w) ▸ (Commute.refl a).zpow_right i)
  have a1 : f ⟨a, u⟩ = 1 := l (Subgroup.mem_zpowers a)
  refine ⟨f, a1, fun o => ?_⟩
  obtain ⟨w, i⟩ := s (ofAdd 1)
  obtain ⟨z, z1, z2⟩ := (e.trans_le ((Subgroup.closure_le (f.ker.map A.subtype)).2 (Set.pair_subset ⟨_, a1, rfl⟩ ⟨_, o, rfl⟩))) w.2
  rw [← Subtype.ext z2, show f z = 1 from z1] at i
  exact zero_ne_one (α := ZMod p) i
theorem exists_open_subgroup_independent_forms_of_not_commute {a b : Y.Q} (n : ¬ Commute a b) : ∃ U : Subgroup Y.Q, IsOpen (U : Set Y.Q) ∧ a ∈ U ∧ b ∈ U ∧ ∃ f g : Y.Q → ℤ_[p], IsZeroExtendedHom U f ∧ IsZeroExtendedHom U g ∧ f a * g b ≠ f b * g a := by
  obtain ⟨N, cr, l⟩ := exists_Cr_subset_of_isOpen Y (isOpen_compl_singleton (x := (a * b)⁻¹ * (b * a))) fun o => n (inv_mul_eq_one.1 o.symm)
  have := normal_of_Cr cr
  have := N.quotient_finite_of_isOpen cr.1
  have := QuotientGroup.discreteTopology cr.1
  have g : IsPGroup p (Y.Q ⧸ N) := (proP_surfaceGroup Y N cr.1 ‹_›).elim fun _ => .of_card
  have n' : ¬ Commute (a : Y.Q ⧸ N) b := fun o => l (QuotientGroup.eq.1 o) rfl
  obtain ⟨A, e⟩ : ∃ A : Subgroup (Y.Q ⧸ N), A = .closure {↑a, ↑b} := ⟨_, rfl⟩
  have u : ↑a ∈ A := e ▸ Subgroup.subset_closure (by simp)
  have v : ↑b ∈ A := e ▸ Subgroup.subset_closure (by simp)
  obtain ⟨f, f1, f2⟩ := exists_zmod_hom_eq_one_ne_one_of_closure_pair g n' e u v
  obtain ⟨f', f3, f4⟩ := exists_zmod_hom_eq_one_ne_one_of_closure_pair g (mt Commute.symm n') (e.trans (by rw [Set.pair_comm])) v u
  have o : IsOpen (A.comap (QuotientGroup.mk' N) : Set Y.Q) := (isOpen_discrete (A : Set (Y.Q ⧸ N))).preimage QuotientGroup.continuous_mk
  have L := fun f : A →* Multiplicative (ZMod p) => exists_padicInt_lift_of_zmod_character₂ o (f.comp ((QuotientGroup.mk' N).subgroupComap A)) ((continuous_of_discreteTopology (f := f)).comp ((QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _))
  obtain ⟨l, l1, l2⟩ := L f
  obtain ⟨m, m1, m2⟩ := L f'
  refine ⟨_, o, u, v, l, m, l1, m1, fun q => ?_⟩
  replace q := congrArg PadicInt.toZMod q
  rw [map_mul, map_mul, show PadicInt.toZMod (l a) = 0 from (l2 ⟨a, u⟩).trans (congrArg toAdd f1), zero_mul] at q
  exact mul_ne_zero (fun o => f2 ((l2 ⟨b, v⟩).symm.trans o)) (fun o => f4 ((m2 ⟨a, u⟩).symm.trans o)) q.symm
theorem exists_not_commute_conj {x : Y.Q} (n : x ≠ 1) : ∃ g, ¬ Commute x (g * x * g⁻¹) := by
  by_contra! H
  obtain ⟨m1, m2, m3, m4⟩ := AbsoluteGrothendieck.NodalSurfaceGroup.malnormal_main p Y.Q Y.g _ _ (proP_surfaceGroup Y) (isProPSurfaceGroup_surfaceSystem_top Y.sf)
  obtain ⟨d, d1, d2⟩ := m1 x n
  obtain ⟨e, -, -, r, -⟩ := m3 d
  have : ∀ g, g ∈ e.range := fun g => r.ge (m2 d g x d1 n d2 (m2 d _ x d1 n d2 (by rwa [(H g).symm.mul_inv_cancel])))
  refine d1.1 (m4 d fun s => ?_)
  obtain ⟨a, rfl⟩ := this s
  obtain ⟨b, rfl⟩ := this d
  rw [← map_mul, mul_comm, map_mul]
end ProPGrothendieck.SO.U
