import ArtinConjecture.SolubleLayers.Main.Defs
import ArtinConjecture.SolubleLayers.FittingIdeals.GroundFields.ConstructionFromData
import ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP
import ArtinConjecture.GaloisFields.Families.Statements.IntermediateStatements
noncomputable section
namespace ArtinSoluble.Main.CrystallineBoundaryPoints
open R.Construct (mem_sup samePl_iff mem_k quadChar quadChar_complexConjugation_eq_one_iff isOver)
open FrobeniusInertiaGalois₂ (Fld Gal mem_Gal Gal_anti)
open ArtinGalois.Data (LieOverSamePlace)
open ArtinGalois.Fam (Datum Coef Lies DatumOf F0 ArisesFromData ToGerm Germ)
variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : Coef B}

theorem samePl_mono {A A' : Fld} (le : A ≤ A') {P Q : Ideal AlgebraicIntegers₃} (hP : P.IsMaximal) (hQ : Q.IsMaximal) (h : LieOverSamePlace A' P Q) : LieOverSamePlace A P Q :=
  (samePl_iff (w := ⟨P, hP⟩) (v := ⟨Q, hQ⟩)).2 (((samePl_iff (w := ⟨P, hP⟩) (v := ⟨Q, hQ⟩)).1 h).imp fun _ k => ⟨Gal_anti le k.1, k.2⟩)

theorem exists_ind (Bz : Z.Base B.p) {j : Qb →+* PadicHodge.Qp B.p} {P} (h : DworkFamily.St.Ind j P) : ∃ g, j = Bz.emb g ∧ P = (Bz.inducedPlace g).ideal := by
  obtain ⟨g, rfl⟩ := Bz.emb_bijective.2 j
  exact ⟨g, rfl, Ideal.ext fun x => (h x).trans (Bz.ind_inducedPlace g x).symm⟩

open ArtinGalois.Fam in
theorem evF_unique (hS : WeightRingProperties) {D : Datum B} {n χ φ} (hl : Arith.Lev (D := D) χ n) (hu : ∀ w, UnrAt w φ) {f f' : AbstractLevelHeckeAlgebra D c n →+* PadicHodge.Qp B.p}
    (h : EvF n χ φ f) (h' : EvF n χ φ f') : f = f' := by
  have e1 := (((hS B D c).2.2.1 χ).2 n hl).1.unique h.1 h'.1
  have e2 : ∀ w i, f (AbstractLevelHeckeAlgebra.mk D c (.X (.inl (w, i)))) = f' (AbstractLevelHeckeAlgebra.mk D c (.X (.inl (w, i)))) := fun w i => by
    obtain ⟨a, ha⟩ := hu w.1
    have := (h.2 w (i + 1) a (by omega) i.2 ha).trans (h'.2 w (i + 1) a (by omega) i.2 ha).symm
    rwa [ArtinGalois.Fam.T, dif_pos ⟨by omega, i.2⟩] at this
  refine Ideal.Quotient.ringHom_ext (I := heckeRelationIdeal D c n) (MvPolynomial.ringHom_ext (RingHom.congr_fun e1) ?_)
  rintro (⟨w, i⟩ | w)
  · exact e2 w i
  obtain ⟨i, k⟩ : ∃ i, (AbstractLevelHeckeAlgebra.mk D c (.X (.inl (w, i))) * AbstractLevelHeckeAlgebra.mk D c (.X (.inr w)) : AbstractLevelHeckeAlgebra D c n) = 1 :=
    ⟨_, (Ideal.Quotient.eq (I := heckeRelationIdeal D c n)).2 (Ideal.subset_span ⟨w, rfl⟩)⟩
  have a := congrArg f k
  have b := congrArg f' k
  rw [map_mul, map_one] at a b
  rw [e2] at a
  exact inv_unique a b

def origin (G : Ground Δ c) : G.fam.TT →+* c.O := (Iwasawa.aug c.O G.A.Wax).toRingHom.comp G.axis.α

theorem isOrigin (hF : FamilyTheorems) (G : Ground Δ c) : G.fam.χ0.IsOrigin := (((hF.f10_1 B G.D G.A c G.φ0 G.seed).2 _ G.fam.can).2 G.fam).1

theorem atOrigin_iff_eq_origin (hF : FamilyTheorems) (hS : ArtinGalois.Fam.WeightRingProperties) (G : Ground Δ c) {x} : G.fam.LiesOverAnchor x ↔ x = (ArtinGalois.Fam.Oof B c.Ep).subtype.comp (origin G) := by
  have o := isOrigin hF G
  suffices k : G.fam.LiesOverAnchor ((ArtinGalois.Fam.Oof B c.Ep).subtype.comp (origin G)) from
    ⟨fun h => (hF.f9_2b B G.D c G.𝔊 G.φ0 G.fam o).2.1.unique h k, fun h => h ▸ k⟩
  obtain ⟨χ, h1, h2, -, ⟨f, f1, f2⟩, -⟩ := G.axis.cl 1 ((ArtinGalois.Fam.Oof B c.Ep).subtype.comp (Iwasawa.aug c.O G.A.Wax).toRingHom) G.φ0 .one
    ⟨by simp, by simp⟩ G.seed.2.2.2
  obtain rfl : χ = G.fam.χ0 := (hS B G.D c).2.2.2.2.1 _ _ (h1.trans o.1.symm) (h2.2.2.2.1.trans o.2.symm)
  obtain ⟨f', g1, g2⟩ := G.fam.hx0.1.2
  refine RingHom.ext (G.fam.surj.forall.2 fun t => tendsto_nhds_unique_of_eventuallyEq (f2 t) (g2 t) ?_)
  filter_upwards [f1, g1] with n a b
  rw [evF_unique hS a.1.2.1 (hF.f10_1 B G.D G.A c G.φ0 G.seed).1.2 a.2 b.2]

end ArtinSoluble.Main.CrystallineBoundaryPoints
