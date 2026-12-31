import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LubinTate.Conjugation
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Fractions.Main
import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.HahnBanachIngleton
noncomputable section
open Filter Topology ArtinSoluble.C.Rec ArtinSoluble.C.Rec.Disc
namespace ArtinSoluble.Z.K.ResidueDiscCover
variable {p : ℕ} [hp : Fact p.Prime] {ι G : Type} [Fintype ι] {D : Disc p ι G} {z : ℂ_[p]} {f : G → ℂ_[p]} {t : G → G}

variable (p) in
structure Inertia where
  s : ℂ_[p] ≃+* ℂ_[p]
  norm : ∀ x, ‖s x‖ = ‖x‖
  fix : ∀ x ∈ Witt p, s x = x

namespace Inertia
variable (g : Inertia p)

open IntermediateField in
theorem near (h : ‖z‖ ≤ 1) : ‖g.s z - z‖ < 1 := by
  obtain ⟨a, l⟩ := (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)).exists_dist_lt z one_pos
  rw [dist_eq_norm] at l
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) a)
  obtain ⟨U⟩ : Nonempty (Unif p ℚ_[p]⟮a⟯) := inferInstance
  obtain ⟨t, ⟨e, c⟩, -⟩ := U.existsUnique_digit (a := AdjoinSimple.gen _ a) (show ‖a‖ ≤ 1 by simpa using Ser.sub_le' h l.le)
  let j : ℚ_[p]⟮a⟯ →+* ℂ_[p] := (algebraMap (PadicAlgCl p) _).comp (algebraMap _ _)
  have N (x) : ‖j x‖ = ‖x‖ := norm_algebraMap' ℂ_[p] x.1
  rw [← N] at c
  replace e := congrArg j e
  rw [map_sub, show j (AdjoinSimple.gen _ a) = a from rfl] at c
  rw [map_pow] at e
  generalize j t = w at c e
  have c : ‖z - w‖ < 1 := by simpa using Ser.add_lt' l c
  have m : w ∈ Witt p := by
    obtain rfl | n := eq_or_ne w 0
    · exact zero_mem _
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_one.2 (pow_pos hp.out.pos U.f)
    exact Subring.le_topologicalClosure _ (Subring.subset_closure ⟨q, fun d => hp.out.not_dvd_one
      ((Nat.dvd_add_right d).1 (hq ▸ dvd_pow_self p U.f_pos.ne')), by simpa [hq, pow_succ, n] using e⟩)
  simpa [g.fix w m] using Ser.sub_lt' ((g.norm _).trans_lt c) c

open PadicHodge in
theorem mem (h : ‖z‖ ≤ 1) (e : ∀ g : Inertia p, g.s z = z) : z ∈ Witt p := by
  obtain ⟨F, c, le, i⟩ := WittSubring.exists_field (p := p)
  let E := (F.comap (algebraMap (PadicAlgCl p) ℂ_[p])).toIntermediateField (K := ℚ_[p]) fun x =>
    (Padic.denseRange_ratCast p).induction_on (p := fun x => algebraMap ℚ_[p] ℂ_[p] x ∈ F) x (c.preimage (continuous_algebraMap _ _))
      fun q => by rw [map_ratCast]; exact SubfieldClass.ratCast_mem _ _
  have C := Leg.CoverConjugation.continuous_σC (p := p)
  have I (g) (m : g ∈ E.fixingSubgroup) : σC g z = z := by
    refine e ⟨.ofBijective (σC g) ⟨RingHom.injective _, fun x => ⟨σC g⁻¹ x, ?_⟩⟩, norm_σC g, ?_⟩
    · exact UniformSpace.Completion.ext' ((C g).comp (C g⁻¹)) continuous_id (by simp [σC_coe]) x
    refine Subring.topologicalClosure_minimal _ (t := (σC g).eqLocus (.id _)) (Subring.closure_le.2 fun x k => ?_) (isClosed_eq (C g) continuous_id)
    have ⟨n, d, e⟩ := k
    obtain ⟨a, rfl⟩ := minpoly.mem_range_of_degree_eq_one (PadicAlgCl p) x (IsAlgClosed.degree_eq_one_of_irreducible _
      (minpoly.irreducible (.of_pow (n := n) (Nat.pos_of_ne_zero (by rintro rfl; simp at d)) (e ▸ isIntegral_one))))
    exact (σC_coe g a).trans (congrArg _ (m ⟨a, le (Subring.le_topologicalClosure _ (Subring.subset_closure k))⟩))
  refine i z (c.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)) h
  obtain ⟨r, h0, hr⟩ := exists_pos_mul_lt hε ((p : ℝ) ^ p)
  obtain ⟨b, hb, hz⟩ := axC E.fixingSubgroup z r h0 fun g hg => by simpa [I g hg] using h0.le
  exact ⟨b, show b ∈ E from (InfiniteGalois.fixedField_fixingSubgroup E).le fun g => hb g g.2, by rw [dist_eq_norm]; exact hz.trans_lt hr⟩

theorem norm_symm (x) : ‖g.s.symm x‖ = ‖x‖ := by rw [← g.norm]; simp

variable (D t) in
def Acts : Prop := ∀ x i b, D.T (t x) i b = g.s (D.T x i b)

namespace Acts
variable {g} (A : g.Acts D t)
include A

theorem series (m : f ∈ D.hol) : D.IsSeries (fun a => g.s.symm (D.coeff f a)) fun x => g.s.symm (f (t x)) :=
  ⟨by simpa only [norm_symm] using (isSeries_coeff m).conv, fun x => by
    simpa [Function.comp_def, mon, A x] using ((isSeries_coeff m).sum (t x)).map g.s.symm (AddMonoidHomClass.isometry_of_norm _ g.norm_symm).continuous⟩

theorem hol (m : f ∈ D.hol) : (fun x => g.s.symm (f (t x))) ∈ D.hol := (A.series m).mem fun _ => trivial

end Acts
end Inertia
end ArtinSoluble.Z.K.ResidueDiscCover
