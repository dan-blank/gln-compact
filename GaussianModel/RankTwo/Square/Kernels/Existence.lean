import GaussianModel.Foundations.CurveSquare.Main
import GaussianModel.Foundations.Graphs.Heights.Main
import GaussianModel.Foundations.Graphs.Boxes.Main
import GaussianModel.Foundations.Graphs.Main
import GaussianModel.Foundations.MovingDivisors.Main
import GaussianModel.Foundations.Fibres.Main
import GaussianModel.Foundations.Integers.Main
import GaussianModel.RankTwo.Lattices.RayClasses
import GaussianModel.RankTwo.BaseField.Windows
import GaussianModel.RankTwo.BaseField.RayClass.Extension
import GaussianModel.Foundations.Motives.GaloisCurves.ArithmeticCurve
import GaussianModel.Foundations.Moduli.Integers.Smooth

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Probe
open GaussianFoundations.Flow (line)
open GaussianFoundations.Moduli (fieldOfConstants)
variable {L L' : Lin} [World L] [World L'] 

theorem exists_sections_image {I : Type} {C : Constants L} {A : I → L.Sub Unit} (σ : Sections C A) (φ : Ext L L') (k : φ.KeepsSlopes) :
    ∃ C' : Constants L', fieldOfConstants C' = (fieldOfConstants C).image φ.toFieldEmbedding ∧ Nonempty (Sections C' fun i => φ (A i)) := by
  have S : Rigid.Scales (φ.toPartialRankEmbedding (C.regular A)) 1 := ⟨zero_le_one, Constants.ample_regular.1, fun g Y _ => φ.map_perm g Y, fun _ => φ.bdl_iff.2,
    by simp +contextual [φ.ht_eq], fun _ _ h t => by simpa only [h0, HarderNarasimhanLattice.h0, Pi.zero_def, map_zero, one_mul, Emb.toPEmb_apply] using Ext.keepsSlopes_iff.1 k 0 h t⟩
  let C' : Constants L' := ⟨C.image φ.toHom, ⟨⟨C.closed.image φ.toEmb, fun g _ ⟨X, x, e⟩ => ⟨_, C.perm g x, e ▸ φ.map_perm g X⟩⟩,
    fun ι _ _ => (C.ample.packing ι).elim fun Φ k => ⟨_, k.1.hom φ.toHom, Φ, k.2, rfl⟩⟩, fun ⟨_, x, e⟩ => e ▸ φ.neutral_iff.2 (C.neutral x)⟩
  have reg : C'.regular (fun i => φ (A i)) ≤ (C.regular A).image φ.toHom := by
    refine Constants.regular_le (Constants.closed_regular.image φ.toEmb) ?_ (fun _ _ _ ⟨X, x, e⟩ => ⟨X, Constants.regular_const x, e⟩)
      fun g i => ⟨perm g (A i), by simp, φ.map_perm ..⟩
    rintro ι _ _ _ q ⟨Y', y', rfl⟩ ⟨Y, y, rfl⟩ a
    have q' : IsSubbundlePair Y' Y := ⟨φ.bdl_iff.1 q.1, φ.bdl_iff.1 q.2, φ.le_iff.1 q.3⟩
    exact ⟨_, Constants.regular_step q' y' y a, by simpa using (S.step_eq y' y q' (Class.hasSteps_stepClosure _) one_pos a).symm⟩
  exact ⟨C', rfl, (S.sections (C' := C') σ φ.toEmb (fun _ _ _ => Constants.regular_const) le_rfl (fun _ => rfl) (fun _ => .rfl)
    fun r b => let ⟨X, x, e⟩ := reg r; ⟨X, x, φ.bdl_iff.1 (e ▸ b), e⟩).nonempty⟩

theorem exists_realisation [HasCopies L] {Θ : GaussianFoundations.Integers.Theta L} {Z : Flow} (N : GaussianFoundations.Integers.Cover Θ Z) {U : Set Site} (n : U.Countable) :
    ∃ (L' : Lin) (_ : World L') (_ : Large L') (R : Realisation N L'),
      (fieldOfConstants R.curve.C).Swaps (fieldOfConstants R.curve.C) ∧ Disjoint R.curve.σ.sites U := by
  obtain ⟨L₁, _, φ, k₁, s, all⟩ := CodesHaveTestExtension.out L
  obtain ⟨L₂, _, ψ, b', k₂, s, lip, isRich_field₂⟩ := (Θ.map φ.weak).exists_rich_extension₂ (s HasCopies.swaps)
  obtain ⟨A, a, fin, inj, gen⟩ := N.exists_generator
  obtain ⟨θ, -, code⟩ := N.exists_classes a inj
  obtain ⟨b, rich, sym, -⟩ := all θ (code a fin) fin
    (Set.eq_univ_of_forall fun u => ⟨(N.act u).restrict gen.le, fun _ _ _ => N.act.const u, fun z => N.act.apply_apply z u a⟩)
  replace sym := sym.map rich ψ
  replace rich := rich.map ψ (Q := Neutral) fun _ => ψ.neutral_iff.2
  obtain ⟨L₃, _, χ, c, k₃, s, e, const, swaps⟩ := Moduli.SpecZ.exists_curve (F := ⟨L₂, _⟩) rich sym (fun u u' e => inj (by simpa using e)) s
  replace sym := sym.map rich χ
  replace rich := rich.map χ (Q := c.C.toClass) fun _ => const
  obtain ⟨L₄, _, ω, k₄, large⟩ := GaussianFoundations.Large.exists_large (Θ.map (χ.comp (ψ.comp φ)).weak).primes s
  obtain ⟨C, image, ⟨σ⟩⟩ := exists_sections_image (e ▸ c.σ) ω k₄.slopes
  have up {ι : Type} [Finite ι] {X : L₃.Sub ι} (m : c.C X) : C (ω X) := image.ge ⟨X, m, rfl⟩
  obtain ⟨c', rfl, e, -⟩ := (rich.map ω (Q := C.toClass) fun _ => up).exists_curve (fun u u' e => inj (by simpa using e)) σ
    fun u n g z X k => sym.map rich.neutral ω u n g z X (C.neutral k)
  let j := ω.comp (χ.comp (ψ.comp φ))
  have const' {ι : Type} [Finite ι] {X : L.Sub ι} (n : Neutral X) : c'.C (j X) := up (const (by simpa))
  replace isRich_field₂ := (isRich_field₂.map χ (Q := c.C.toClass) fun _ => const).map ω (Q := c'.C.toClass) fun _ => up
  obtain ⟨S, count, o⟩ := exists_on_of_continuous c'.continuous
  obtain ⟨T, count', o'⟩ := exists_on_of_continuous Θ.uniformContinuous.continuous
  obtain ⟨π, d⟩ := Site.exists_disjoint c'.σ.countable ((count.union count').union n)
  obtain ⟨d, d'⟩ := Set.disjoint_union_right.1 d.symm
  refine ⟨L₄, _, large, ⟨j, k₄.comp (k₃.comp (k₂.comp k₁.keeps)), large.swaps, { c' with σ := c'.σ.copy π, off := fun z => On.compl (On.inl (o z)) d },
    const', fun m => ?_, ⟨A, a, congrFun e⟩, fun t => j.on_iff.2 (On.compl (On.inr (o' t)) d), ⟨b', lip, isRich_field₂⟩, fun D G l cD cG => ?_⟩, ?_, d'⟩
  · exact (fieldOf_le (F := .preimage j.toFieldEmbedding ⟨c'.Alg, c'.closed_alg, fun _ _ => c'.alg_perm.2⟩)).2
      ⟨fun _ _ _ n => c'.alg_of_const (const' n), fun z => by have := c'.alg_code z; rwa [e] at this⟩ (gen.ge m)
  · obtain ⟨p, u, g⟩ := isRich_field₂.exists_generic (fun _ _ _ m => c'.C.neutral (l m)) cD cG
    exact ⟨_, g, MeasureTheory.frequently_ae_iff.1 (frequently_pure p (j.continuous.comp Θ.code.uniformContinuous.continuous) u)⟩
  · exact image ▸ swaps.image _

end RankTwoForms
