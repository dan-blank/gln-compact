import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Reductions
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.ConstantAutomorphismStatements
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.GroupGenus
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.OpenSubgroupFixedField.InertiaConjugation
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.FunctionsBaseChange
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Rigidity.FiniteOrderCharacter
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.DenseGenerators
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.GroupElementAction
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.ConjugationExtension
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ConstantExtension.CosetSums
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.SemilinearExtension

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open IntermediateField Module Filter ProPGrothendieck.AbsoluteGenusZero.N
open ProPGrothendieck.MeasureValuedCocycles (Pf)
variable {p : ℕ} [Fact p.Prime] {Ω F : Type} [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra Ω F] [IsAlgClosed F] {C C' C'' : IntermediateField Ω F}
variable (p) in
abbrev CompleteCurveHomSpan (C : IntermediateField Ω F) := Submodule.span ℂ_[p] (PadicComplexHoms p (MaxProPUnramifiedKernel C ∅ p : Set (Ge C)))
omit [IsAlgClosed F] in
theorem exists_geometric_conj_ringAut (a : RingAut F) (h : ∀ z, a z ∈ C' → z ∈ C) (u : Ge C) : ∃ w : Ge C', ∀ z, w.1 (a z) = a (u.1 z) :=
  (ge_fix (a * u.1.toRingEquiv * a⁻¹) fun z m => (congrArg a (u.1.commutes ⟨a.symm z, h _ ((a.apply_symm_apply z).symm ▸ m)⟩)).trans (a.apply_symm_apply z)).imp
    fun _ e z => (e _).symm.trans (congrArg (fun y => a (u.1 y)) (a.symm_apply_apply z))
omit [IsAlgClosed Ω] [IsAlgClosed F] in
theorem in_inv {R : Type} {a : RingAut F} {l : Ge C → R} {l' : Ge C' → R} (h : CarriesFunctionTo a l l') : CarriesFunctionTo ⇑a⁻¹ l' l := fun u v e =>
  (h v u fun z => a.symm_apply_eq.1 ((e _).symm.trans (congrArg v.1 (a.symm_apply_apply z)))).symm
omit [IsAlgClosed F] in
theorem transport_unique {R : Type} {a : RingAut F} (h : ∀ z ∈ C, a z ∈ C') {l : Ge C → R} {l' l'' : Ge C' → R} (i : CarriesFunctionTo a l l') (j : CarriesFunctionTo a l l'') : l' = l'' := funext fun v => by
  obtain ⟨u, e⟩ := exists_geometric_conj_ringAut (C' := C) a⁻¹ (fun z m => a.apply_symm_apply z ▸ h _ m) v
  exact (in_inv i v u e).symm.trans (in_inv j v u e)
omit [IsAlgClosed F] in
theorem in_cmp {a b c : RingAut F} (h : ∀ z, a z ∈ C' → z ∈ C) (e : ∀ z ∈ C, c z = b (a z)) {l : CompleteCurveHomSpan p C} {l' : Ge C' → ℂ_[p]} {l'' : Ge C'' → ℂ_[p]} (i : CarriesFunctionTo a l.1 l') (j : CarriesFunctionTo b l' l'') : CarriesFunctionTo c l.1 l'' := fun u v k => by
  obtain ⟨n, w⟩ := ge_fix (C := C) ((b * a)⁻¹ * c) fun z m => (b * a).symm_apply_eq.2 (e z m)
  replace w : ∀ z, c z = b (a (n.1 z)) := fun z => (b * a).symm_apply_eq.1 (w z)
  obtain ⟨x, y⟩ := exists_geometric_conj_ringAut a h (n * u * n⁻¹)
  refine (j x v (a.surjective.forall.2 (n.1.surjective.forall.2 fun z => ?_))).trans ((i _ x y).trans (hc_apply_conj (mem_hc_of_mem_span l) n u))
  rw [y, ← w, k, w]
  exact congrArg (fun t => b (a (n.1 (u.1 t)))) (n.1.symm_apply_apply z).symm
theorem in_mv (hC : Cv C ∅) (hC' : Cv C' ∅) (a : ConstantPreservingAutomorphisms Ω F) (ha : ∀ z ∈ C, a.1.1 z ∈ C') : ∃ (r : Ge C' → Ge C) (τ : CompleteCurveHomSpan p C →ₗ[ℂ_[p]] CompleteCurveHomSpan p C'), (∀ l, (τ l).1 = l.1 ∘ r) ∧
    (∀ u z, a.1.1 ((r u).1 z) = u.1 (a.1.1 z)) ∧ (∀ l ∈ PadicH1OfSubfield p C, l ∘ r ∈ PadicH1OfSubfield p C') ∧ ∀ l, CarriesFunctionTo a.1.1 l.1 (τ l).1 := by
  have := hC.2.2.2.1
  have := hC'.2.2.2.1
  obtain ⟨r0, hc, hr⟩ := exists_continuous_restriction_hom (M := C) (M' := C') ((a.1.1.toRingHom.comp (algebraMap C F)).codRestrict C' fun z => ha z.1 z.2) a.1.1.toRingHom fun _ => rfl
  let r : Ge C' →* Ge C := (r0.comp (Ge C').subtype).codRestrict _ fun u => algEquiv_mem_geometricGroup_of_isAlgClosed C _
  have h1 : Continuous r := (hc.comp continuous_subtype_val).subtype_mk _
  have h3 : ∀ u z, a.1.1 ((r u).1 z) = u.1 (a.1.1 z) := fun u z => hr u.1 z
  exact ⟨r, (LinearMap.funLeft ℂ_[p] ℂ_[p] r).restrict fun l m => let ⟨q1, q2, q3⟩ := hc_mem.1 m
      hc_mem.2 ⟨q1.comp h1, fun x y => (congrArg l (r.map_mul x y)).trans (q2 _ _), fun u o => q3 _ (ge_nu a r h1 h3 u o)⟩, fun _ => rfl, h3,
    fun l m => let ⟨q1, q2, q3⟩ := h1_mem.1 m; h1_mem.2 ⟨q1.comp h1, fun x y => (congrArg l (r.map_mul x y)).trans (q2 _ _), fun u o => q3 _ (ge_nu a r h1 h3 u o)⟩,
    fun l u v e => congrArg l.1 (Subtype.ext (AlgEquiv.ext fun z => a.1.1.injective ((h3 v z).trans (e z))))⟩
omit [IsAlgClosed F] in
theorem isCurve_adjoin_of_trdeg_eq_one (h : Algebra.trdeg Ω F = 1) {t : Set F} (f : t.Finite) {u} (m : u ∈ adjoin Ω t) (n : u ∉ Set.range (algebraMap Ω F)) : Cv (adjoin Ω t) ∅ :=
  have := trdeg_eq_one_and_isAlgebraic_of_transcendental_mem h (adjoin Ω t) m fun x => n (exists_algebraMap_eq_of_isAlgClosed x)
  ⟨fg_adjoin_of_finite f, this.1, eq_bot_of_isAlgClosed_of_isAlgebraic _, this.2, Set.finite_empty⟩
theorem in_rho {Γ : Type} [Group Γ] {r : ℕ} {C : Fin r → IntermediateField Ω F} (cC : ∀ i, Cv (C i) ∅) (σ : Γ →* Equiv.Perm (Fin r)) (a : Γ → Fin r → ConstantPreservingAutomorphisms Ω F) (a3 : ∀ e i z, (a e i).1.1 z ∈ C (σ e i) ↔ z ∈ C i)
    (a4 : ∀ e e' i, ∀ z ∈ C i, (a (e' * e) i).1.1 z = (a e' (σ e i)).1.1 ((a e i).1.1 z)) : ∃ ρ : Γ →* End ℂ_[p] (CurveHomProduct p C), ∀ e l i, CarriesFunctionTo (a e i).1.1 (l i).1 (ρ e l (σ e i)).1 := by
  choose _ τ _ _ _ hτ using fun e j => in_mv (p := p) (cC _) (cC j) (a e ((σ e).symm j)) fun z m => by
    have := (a3 e _ z).2 m
    rwa [(σ e).apply_symm_apply] at this
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Γ → End ℂ_[p] (CurveHomProduct p C), ∀ e l i j, j = σ e i → CarriesFunctionTo (a e i).1.1 (l i).1 (ρ e l j).1 := ⟨fun e => LinearMap.pi fun j => τ e j ∘ₗ LinearMap.proj _, fun e l i j w => by
    obtain rfl := (σ e).symm_apply_eq.2 w
    exact hτ e j _⟩
  refine ⟨⟨⟨ρ, LinearMap.ext fun l => funext fun i => Subtype.ext ?_⟩, fun e' e => LinearMap.ext fun l => funext ((σ (e' * e)).surjective.forall.2 fun i => Subtype.ext ?_)⟩, fun e l i => hρ e l i _ rfl⟩
  · have w : ∀ z ∈ C i, (a 1 i).1.1 z = (1 : RingAut F) ((1 : RingAut F) z) := fun z m => (a 1 i).1.1.injective (by simpa using (a4 1 1 i z m).symm)
    have v : CarriesFunctionTo (1 : RingAut F) (l i).1 (l i).1 := fun u v e => congrArg _ (Subtype.ext (AlgEquiv.ext e))
    exact transport_unique (fun z m => (w z m).symm ▸ m) (hρ 1 l i i (by simp)) (in_cmp (fun _ => id) w v v)
  · exact transport_unique (fun z => (a3 _ i z).2) (hρ _ l i _ rfl) (in_cmp (fun z => (a3 e i z).1) (a4 e e' i) (hρ e l i _ rfl) (hρ e' _ _ _ (by simp)))
end ProPGrothendieck.AbsoluteGenusZero
