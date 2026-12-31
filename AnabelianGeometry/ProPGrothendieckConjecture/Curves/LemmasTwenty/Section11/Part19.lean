import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part17

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.K
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_continuous_transfer_prod {G A I : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CommGroup A] [TopologicalSpace A] [ContinuousMul A] [Fintype I]
    (C : Subgroup G) (o : IsOpen (C : Set G)) (φ : C →* A) (cφ : Continuous φ) (t : I → G) (b : Function.Bijective fun i => (t i : G ⧸ C)) :
    ∃ e : G →* A, Continuous e ∧ ∀ d, ∃ (π : Equiv.Perm I) (c : I → C), (∀ i, d * t i = t (π i) * c i) ∧ e d = ∏ i, φ (c i) := by
  let E := Equiv.ofBijective _ b
  let π : G → Equiv.Perm I := fun d => (E.trans (MulAction.toPerm d)).trans E.symm
  have h1 : ∀ d i, (t (π d i) : G ⧸ C) = (d * t i : G) := fun d i => E.apply_symm_apply _
  have h2 : ∀ a d i, π (a * d) i = π a (π d i) := fun a d i => by simp [π, mul_smul]
  let c : G → I → C := fun d i => ⟨(t (π d i))⁻¹ * (d * t i), QuotientGroup.eq.1 (h1 d i)⟩
  have := QuotientGroup.discreteTopology o
  refine ⟨MonoidHom.mk' (fun d => ∏ i, φ (c d i)) fun a d => ?_, continuous_finsetProd _ fun i _ => cφ.comp (Continuous.subtype_mk ?_ _), fun d => ⟨π d, c d, fun i => by simp [c], rfl⟩⟩
  · rw [← Equiv.prod_comp (π d) fun i => φ (c a i), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← map_mul]
    exact congrArg φ (Subtype.ext (by simp [c, h2, mul_assoc]))
  · have k : Continuous fun d : G => t (E.symm ((d * t i : G) : G ⧸ C)) :=
      (continuous_of_discreteTopology (f := fun q : G ⧸ C => t (E.symm q))).comp (QuotientGroup.continuous_mk.comp (continuous_mul_const (t i)))
    exact k.inv.mul (continuous_id.mul continuous_const)
end ProPGrothendieck.CurveTowers.T.K
