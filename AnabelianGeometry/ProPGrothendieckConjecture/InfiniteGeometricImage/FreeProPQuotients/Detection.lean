import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.LocallyConstantModule
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.DualBasis

noncomputable section
namespace ProPGrothendieck.SO.V
open MulAction Subgroup Topology AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.SO.U (IsFreeProPQuotient)
open scoped Pointwise Classical
variable {p : ℕ} [hp : Fact p.Prime]
variable {B : Type} [Group B] [TopologicalSpace B] [MeasureValuedCocycles.Pf B] {s : Finset B} (h : ProP p B) (d : Dense (Subgroup.closure (s : Set B) : Set B)) {F : Subgroup B}
include h
omit hp [MeasureValuedCocycles.Pf B] in
theorem isPGroup_quotient_of_isOpen {O : Subgroup B} (o : IsOpen (O : Set B)) [n : O.Normal] : IsPGroup p (B ⧸ O) := (h O o n).elim fun _ e => .of_card e
theorem v1_max {H : Subgroup B} (c : IsClosed (H : Set B)) (n : H ≠ ⊤) : ∃ U : Subgroup B, IsOpen (U : Set B) ∧ U.index = p ∧ H ≤ U := by
  obtain ⟨x, m⟩ := not_forall.1 (mt (eq_top_iff' H).2 n)
  obtain ⟨O, o, _, l⟩ := exists_open_normal_subset₂ (c.isOpen_compl.preimage (continuous_mul_const x)) (by simpa using m)
  have := O.quotient_finite_of_isOpen o
  obtain ⟨f, a, b⟩ := C.exists_surjective_zmod_le_ker_of_isPGroup (isPGroup_quotient_of_isOpen h o) (H := H.map (QuotientGroup.mk' O)) fun e => by
    obtain ⟨y, u, v⟩ := e.ge (mem_top (x : B ⧸ O))
    exact l (by simpa using ‹O.Normal›.conj_mem _ (inv_mem (QuotientGroup.eq.1 v)) x : y * x⁻¹ ∈ O) (by simpa using u)
  refine ⟨(f.comp (QuotientGroup.mk' O)).ker, isOpen_mono (fun y m => by simp [(QuotientGroup.eq_one_iff y).2 m]) o, ?_, fun y m => b ⟨y, m, rfl⟩⟩
  rw [index_ker, MonoidHom.range_eq_top.2 (show Function.Surjective (f.comp (QuotientGroup.mk' O)) from a.comp (QuotientGroup.mk'_surjective O))]
  simp
include d
omit h d hp
include hp h d
variable (fc : FreeProPCentralizers) (o : IsOpen (F : Set B)) (f : IsFreeProPQuotient p (⊥ : Subgroup F))
include fc o f
variable (fz : FZ) {c : B} (c1 : c ^ p = 1) (c2 : c ≠ 1)
include fz c1 c2
omit h d fc o f fz c1 c2 hp
end ProPGrothendieck.SO.V
