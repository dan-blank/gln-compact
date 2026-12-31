import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.CommonKernel
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.CommutingLinearMap
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.FieldMaps.LevelMaps.ThricePuncturedLine
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.KernelAndConstants

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField
variable {p : ℕ} [Fact p.Prime] {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {L : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω] {C : Set (ValuationSubring L)}
omit [CharZero K] [IsAlgClosed Ω] in
theorem mem_kernel_restrictScalars_iff {A : IntermediateField K Ω} [Algebra.IsAlgebraic K A] (M : IntermediateField A Ω) (D : Set (ValuationSubring M)) (s : ProPGrothendieck.Ge (M.restrictScalars K)) (t : ProPGrothendieck.Ge M) (e : s.1 = t.1) :
    s ∈ NuS (M.restrictScalars K) D {p} ↔ t ∈ NuS M D {p} := by
  rw [proSigmaKernel_singleton_eq_maxProPUnramifiedKernel M D Fact.out]
  obtain ⟨s, m⟩ := s
  obtain rfl : s = t.1 := e
  exact (SetLike.ext_iff.1 (proSigmaKernel_singleton_eq_maxProPUnramifiedKernel (M.restrictScalars K) D Fact.out) _).trans ((Subgroup.mem_map_iff_mem (ProPGrothendieck.Ge _).subtype_injective).symm.trans
    ((SetLike.ext_iff.1 (maxProPUnramifiedKernel_restrictScalars_map (K := K) M D p) t.1).trans (Subgroup.mem_map_iff_mem (ProPGrothendieck.Ge M).subtype_injective)))
theorem exists_level_hyperbolic_completion (hp : p ≠ 2) (ι : Nonempty (AlgebraicClosure K →+* PadicAlgCl p)) (f : L.FG) (d : Algebra.trdeg K L = 1) (c : C.Finite) (na : ∃ x y : ProPGrothendieck.Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L C {p}) :
    ∃ M, L ≤ M ∧ M.FG ∧ (∀ u ∈ NuS L C {p}, ∀ x ∈ M, u.1 x = x) ∧ ∃ x y : ProPGrothendieck.Ge M, x * y * x⁻¹ * y⁻¹ ∉ NuS M ∅ {p} := by
  obtain ⟨A, le, al, a⟩ : ∃ A ≤ L, Algebra.IsAlgebraic K A ∧ ∀ x ∈ L, IsAlgebraic K x → x ∈ A := ⟨L ⊓ algebraicClosure K Ω, inf_le_left,
    ⟨fun x => isAlgebraic_iff.2 (mem_algebraicClosure_iff.1 x.2.2)⟩, fun x u v => ⟨u, mem_algebraicClosure_iff.2 v⟩⟩
  obtain ⟨M, rfl⟩ : ∃ M : IntermediateField A Ω, M.restrictScalars K = L := ⟨extendScalars le, rfl⟩
  have aM : Algebra.IsAlgebraic M Ω := ‹Algebra.IsAlgebraic (M.restrictScalars K) Ω›
  have : Algebra.EssFiniteType K M := essFiniteType_iff.2 f
  have : CharZero A := algebraRat.charZero _
  have : Algebra.IsAlgebraic K (AlgebraicClosure A) := .trans K A _
  obtain ⟨x, y, na⟩ := na
  obtain ⟨N, l, ⟨S, hS⟩, fx, u, v, n⟩ := exists_complete_level_nonabelian (p := p) (L := M) (C := C) hp ⟨essFiniteType_iff.1 (.of_comp K A M),
    by rw [← d, hs_tr, hs_tr, ← trdeg_add_eq K A, trdeg_eq_zero (R := K), zero_add],
    bot_unique fun x u => ⟨⟨x, a _ x.2 ((isAlgebraic_iff.1 (mem_algebraicClosure_iff.1 u)).restrictScalars K)⟩, rfl⟩, aM, c⟩
    (ι.map fun i => i.comp (IsAlgClosed.lift : _ →ₐ[K] AlgebraicClosure K).toRingHom)
    ⟨⟨x.1, (hn_ge (K := K) M).le x.2⟩, ⟨y.1, (hn_ge (K := K) M).le y.2⟩, fun m => na ((mem_kernel_restrictScalars_iff M C _ _ rfl).2 m)⟩
  refine ⟨N.restrictScalars K, l, ?_, fun s m => fx ⟨s.1, (hn_ge (K := K) M).le s.2⟩ ((mem_kernel_restrictScalars_iff M C _ _ rfl).1 m),
    ⟨u.1, (hn_ge (K := K) N).ge u.2⟩, ⟨v.1, (hn_ge (K := K) N).ge v.2⟩, fun m => n ((mem_kernel_restrictScalars_iff N ∅ _ _ rfl).1 m)⟩
  have e : N.restrictScalars K = A ⊔ adjoin K (S : Set Ω) := by rw [← hS, restrictScalars_adjoin_eq_sup]
  rw [show N.restrictScalars K = M.restrictScalars K ⊔ adjoin K (S : Set Ω) from le_antisymm (e.trans_le (sup_le_sup_right le _)) (sup_le l (le_sup_right.trans e.ge))]
  exact fg_sup f ⟨S, rfl⟩
end ProPGrothendieck.HyperbolicCurves
