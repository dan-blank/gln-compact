import GaussianModel.Foundations.Moduli.ProperCover.ForgetFiniteGroup
import GaussianModel.Foundations.Moduli.Primes
import GaussianModel.Foundations.Moduli.Tripod.Main
import GaussianModel.Foundations.Moduli.Integers.Fields
import GaussianModel.Foundations.Nullstellensatz.CocycleCorrection.Complements
import GaussianModel.Foundations.Lines.Main
import GaussianModel.Foundations.Moduli.Regular.Main
import GaussianModel.Foundations.Moduli.Regular.Flat
import GaussianModel.Foundations.Moduli.Germ.Main
import GaussianModel.Foundations.Moduli.Crossings.Main
import GaussianModel.Foundations.Moduli.Invariant.FlowAction
import GaussianModel.Foundations.Moduli.Invariant.Points
import GaussianModel.Foundations.Moduli.Integers.Main
import GaussianModel.Foundations.Moduli.Matrices.Geometry
import GaussianModel.Foundations.Moduli.Height.Sections
import GaussianModel.Foundations.Moduli.PrimeMultiplicityOne.Point
import GaussianModel.Foundations.Moduli.Integers.Enlargement

namespace GaussianFoundations.Integers.Proper
open Lin.Sub Filter Topology Galois Places MeasureTheory Set Probe Moduli.Proper

theorem exists_symmetric {L : Lin} [World L] [Large L] {Θ : Theta L} {Z : Flow} (N : Cover Θ Z) :
    ∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L') (R : Realisation N L'),
      (Moduli.fieldOfConstants R.curve.C).Swaps (Moduli.fieldOfConstants R.curve.C) := by
  obtain ⟨L₁, _, φ, k₁, s, all⟩ := CodesHaveTestExtension.out L
  obtain ⟨L₂, _, ψ, b', k₂, s, lip, isRich_field₂⟩ := (Θ.map φ.weak).exists_rich_extension₂ (s HasCopies.swaps)
  obtain ⟨A, a, fin, inj, gen⟩ := N.exists_generator
  obtain ⟨θ, -, code⟩ := N.exists_classes a inj
  obtain ⟨b, rich, sym, -⟩ := all θ (code a fin) fin
    (eq_univ_of_forall fun u => ⟨(N.act u).restrict gen.le, fun _ _ _ => N.act.const u, fun z => N.act.apply_apply z u a⟩)
  obtain ⟨L₃, _, χ, c, k₃, s, e, const, swaps⟩ := Moduli.SpecZ.exists_curve (F := ⟨L₂, _⟩) (rich.map ψ (Q := Neutral) fun _ => ψ.neutral_iff.2)
    (sym.map rich ψ) (fun u u' e => inj (φ.eq_iff.1 (ψ.eq_iff.1 e))) s
  let j := χ.comp (ψ.comp φ)
  have const' {ι : Type} [Finite ι] {X : L.Sub ι} (n : Neutral X) : c.C (j X) := const (ψ.neutral_iff.2 (φ.neutral_iff.2 n))
  replace isRich_field₂ := isRich_field₂.map χ (Q := c.C.toClass) fun _ => const
  obtain ⟨S, count, o⟩ := exists_on_of_continuous c.continuous
  obtain ⟨T, count', o'⟩ := exists_on_of_continuous Θ.uniformContinuous.continuous
  obtain ⟨π, d⟩ := Site.exists_disjoint c.σ.countable (count.union count')
  refine ⟨L₃, _, inferInstance, inferInstance,
    ⟨j, k₃.comp (k₂.comp k₁.keeps), s, { c with σ := c.σ.copy π, off := fun z => On.compl (On.inl (o z)) d.symm }, const', fun m => ?_,
    ⟨A, a, congrFun e⟩, fun t => j.on_iff.2 (On.compl (On.inr (o' t)) d.symm), ⟨b', lip, isRich_field₂⟩, fun D G l cD cG => ?_⟩, swaps⟩
  · exact (fieldOf_le (F := .preimage j.toFieldEmbedding ⟨c.Alg, c.closed_alg, fun _ _ => c.alg_perm.2⟩)).2
      ⟨fun _ _ _ n => c.alg_of_const (const' n), fun z => by have := c.alg_code z; rwa [e] at this⟩ (gen.ge m)
  · obtain ⟨p, u, g⟩ := isRich_field₂.exists_generic (fun _ _ _ m => c.C.neutral (l m)) cD cG
    exact ⟨_, g, frequently_ae_iff.1 (frequently_pure p (j.continuous.comp Θ.code.uniformContinuous.continuous) u)⟩

end GaussianFoundations.Integers.Proper
