import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.HyperplaneCocycleStatement
import AnabelianGeometry.ProPGrothendieckConjecture.Main
import AnabelianGeometry.ProPGrothendieckConjecture.DifferentialForms.Main

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion IntermediateField
open AbsoluteGrothendieck.L0 (Qb chi form GaussField₂)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base Arith)
section
variable {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
theorem exists_countable_cofinal_open_subgroups₂ (h : ∃ s : Finset Q, (Subgroup.closure (s : Set Q)).topologicalClosure = ⊤) :
    ∃ C : Set (Subgroup Q), C.Countable ∧ (∀ N ∈ C, IsOpen (N : Set Q)) ∧
      ∀ U : Subgroup Q, IsOpen (U : Set Q) → ∃ N ∈ C, N ≤ U := by
  classical
  obtain ⟨s, hs⟩ := h
  let S : ∀ n : ℕ, (s → Equiv.Perm (Fin n)) → Set (Subgroup Q) := fun n α =>
    {N | IsOpen (N : Set Q) ∧ ∃ t : Q →* Equiv.Perm (Fin n), (∀ i : s, t i = α i) ∧ N = t.ker}
  refine ⟨⋃ n, ⋃ α, S n α, ?_, ?_, fun U hU => ?_⟩
  · refine Set.countable_iUnion fun n => Set.countable_iUnion fun α => Set.Subsingleton.countable ?_
    rintro _ ⟨o, t, ht, rfl⟩ _ ⟨o', t', ht', rfl⟩
    have h1 : IsOpen (t.eqLocus t' : Set Q) := Subgroup.isOpen_mono (H₁ := t.ker ⊓ t'.ker)
      (fun d hd => (MonoidHom.mem_ker.1 hd.1).trans (MonoidHom.mem_ker.1 hd.2).symm) (o.inter o')
    have h2 := Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le (t.eqLocus t')).2 fun d (hd : d ∈ (s : Set Q)) =>
      (ht ⟨d, hd⟩).trans (ht' ⟨d, hd⟩).symm) (Subgroup.isClosed_of_isOpen _ h1)
    rw [show t = t' from MonoidHom.ext fun d => h2 (hs ▸ Subgroup.mem_top d)]
  · intro N hN
    simp only [Set.mem_iUnion] at hN
    obtain ⟨_, _, hN⟩ := hN
    exact hN.1
  · have : Finite (Q ⧸ U) := U.quotient_finite_of_isOpen hU
    have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have hN : IsOpen (U.normalCore : Set Q) :=
      Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.normalCore_isClosed (U.isClosed_of_isOpen hU))
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Q ⧸ U)
    let u : Q →* Equiv.Perm (Fin n) := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom Q (Q ⧸ U))
    have hu : u.ker = U.normalCore := by
      rw [U.normalCore_eq_ker]
      ext d
      simp only [u, MonoidHom.mem_ker, MonoidHom.comp_apply]
      exact map_eq_one_iff _ e.permCongrHom.injective
    refine ⟨U.normalCore, ?_, U.normalCore_le⟩
    simp only [Set.mem_iUnion]
    exact ⟨n, fun i => u i, hN, u, fun _ => rfl, hu.symm⟩
variable [T2Space Q] [TotallyDisconnectedSpace Q] (hS : ∃ s : Finset Q, (Subgroup.closure (s : Set Q)).topologicalClosure = ⊤)
include hS
end
end ProPGrothendieck.MetabelianQuotients
