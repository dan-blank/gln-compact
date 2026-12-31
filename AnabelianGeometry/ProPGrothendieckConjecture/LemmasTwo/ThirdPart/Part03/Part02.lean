import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.TransferAdditiveMap
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.ConjugationExtension
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part03.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.G
open IntermediateField Module Filter ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N
open AbsoluteGrothendieck.L0 (Qb)
open scoped Classical
variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]
section
variable {p : ℕ} [Fact p.Prime] {C C' : IntermediateField Ω F}
theorem g_ac (a b : ConstantPreservingAutomorphisms Ω F) (x) : ac p (a * b) x = ac p a (ac p b x) := x.inductionOn fun f => congrArg Germ.ofFun (funext fun u => congrArg f (by group))
end
variable [IsAlgClosed Ω] {C C' X : IntermediateField Ω F}
theorem exists_galois_intertwining_ringAut (a : RingAut F) (h : ∀ z ∈ C, a z ∈ C') (v : Ge C') : ∃ u : Ge C, ∀ z, v.1 (a z) = a (u.1 z) :=
  ⟨geometricElementOfFixing C (a⁻¹ * (geS v).1.1 * a) fun z m => a.symm_apply_eq.2 (v.1.commutes ⟨_, h z m⟩), fun _ => (a.apply_symm_apply _).symm⟩
variable [IsAlgClosed F] (cv : Cv C ∅)
include cv
section
variable {p : ℕ} [Fact p.Prime] {a b : ConstantPreservingAutomorphisms Ω F} {x : PadicGermSpace p Ω F}
omit [IsAlgClosed F] in
theorem g_hg : x ∈ GermSpanOfClasses p C ↔ ∃ l : PadicH1OfSubfield p C, groupMapGerm p C l.1 = x :=
  ⟨fun h => (Submodule.span_le (p := (groupMapGerm p C ∘ₗ (PadicH1OfSubfield p C).subtype).range)).2 (by rintro _ ⟨l, o⟩; exact ⟨l, ((gof_iff_eq_groupMapGerm cv.1).1 o).symm⟩) h, fun ⟨l, e⟩ => Submodule.subset_span ⟨l, e ▸ gof_groupMapGerm _⟩⟩
theorem g_mv (cv' : Cv C' ∅) (h : ∀ z ∈ C, a.1.1 z ∈ C') (l : PadicH1OfSubfield p C) (l' : PadicH1OfSubfield p C') : CarriesFunctionTo a.1.1 l.1 l'.1 ↔ ac p a (groupMapGerm p C l.1) = groupMapGerm p C' l'.1 := ((ge_mv cv cv' a h l (gof_groupMapGerm _)).2 l').trans (gof_iff_eq_groupMapGerm cv'.1)
theorem action_eq_self_of_fixes_field (h : ∀ z ∈ C, a.1.1 z = z) (m : x ∈ GermSpanOfClasses p C) : ac p a x = x := by
  obtain ⟨l, rfl⟩ := (g_hg cv).1 m
  obtain ⟨w, e⟩ := ge_fix a.1.1 h
  refine (g_mv cv cv (fun z o => (h z o).symm ▸ o) l l).1 fun u v o => add_right_cancel (b := l.1 w) ?_
  rw [← (ge_h1.1 l.2).2.1, add_comm, ← (ge_h1.1 l.2).2.1]
  exact congrArg l.1 (Subtype.ext (AlgEquiv.ext fun z => (congrArg v.1 (e z)).symm.trans ((o z).trans (e _))))
theorem action_eq_of_eqOn_field (h : ∀ z ∈ C, a.1.1 z = b.1.1 z) (m : x ∈ GermSpanOfClasses p C) : ac p a x = ac p b x := by
  rw [← mul_inv_cancel_left b a, g_ac, action_eq_self_of_fixes_field cv (a := b⁻¹ * a) (fun z o => b.1.1.symm_apply_eq.2 (h z o)) m]
variable [CharZero Ω]
theorem g_dn (rb : CompleteCurveMapsFreeValues) (m : Nonempty (Ω →+* Qb p)) : ∃ (I : Type) (_ : Fintype I) (x : I → Ge C) (l : I → PadicH1OfSubfield p C), (∀ v : PadicH1OfSubfield p C, (∀ i, v.1 (x i) = 0) → v = 0) ∧ ∀ w ∈ AbsoluteGenusZero.PadicComplexHoms p (MaxProPUnramifiedKernel C ∅ p : Set (Ge C)), (w = ∑ j, w (x j) • fun u => (l j).1 u • 1) ∧
    ∀ f : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p], f ∘ w ∈ PadicH1OfSubfield p C := by
  obtain ⟨g, x, -, b, c⟩ := rb p Ω F C m cv
  choose l hl using fun j => b.2 (Pi.single j 1)
  refine ⟨_, inferInstance, x, l, fun v o => b.1 (funext o), fun w o => ?_⟩
  have e : w = ∑ j, w (x j) • fun u => (l j).1 u • 1 := c.injOn o (hc_mem.1 (sum_mem fun j _ => Submodule.smul_mem _ _ (j1_up (l j).2 _))) (funext fun i => by
    have : ∀ j, (l j).1 (x i) = (Pi.single j 1 : _ → ℚ_[p]) i := fun j => congrFun (hl j) i
    simp [this, Pi.single_apply, -Fintype.sum_sum_type])
  refine ⟨e, fun f => ?_⟩
  rw [show f ∘ w = ∑ j, f (w (x j)) • (l j).1 from funext fun u => by conv_lhs => rw [e]
                                                                      simp [mul_comm]]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (l j).2
end
variable [CharZero Ω]
omit cv
end ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.G
