import AnabelianGeometry.ProPGrothendieckConjecture.Birational.CurveOverAlgebraicNumbers
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.GenericPoint
import AnabelianGeometry.ProPGrothendieckConjecture.Birational.AlgebraicCurves.EmbeddingOpenMap
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.PuncturedCurves.TripodFreeFactor.TripodPlaces
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.MapSubspace
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ConstantExtension.FieldExtension
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.ConstantExtension
import AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Part06
import AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Part07

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField
theorem exists_algEquiv_extending_of_compositum {M W M' Ω : Type} [Field M] [Field W] [Algebra M W] [IsGalois M W] [Field M'] [Field Ω] [Algebra M' Ω] [IsGalois M' Ω] (J : W →+* Ω)
    (h : ∀ z, J z ∈ Set.range (algebraMap M' Ω) ↔ z ∈ Set.range (algebraMap M W)) (σ : W ≃ₐ[M] W) : ∃ s : Ω ≃ₐ[M'] Ω, ∀ z, s (J z) = J (σ z) := by
  obtain ⟨b, c, e⟩ := CuspidalExtension.exists_continuous_galois_restriction₂ (L := M) (L' := M') J fun c => (h _).2 ⟨c, rfl⟩
  obtain ⟨s, rfl⟩ : σ ∈ b.range := (InfiniteGalois.fixingSubgroup_fixedField ⟨b.range, (isCompact_range c).isClosed⟩).le ((mem_fixingSubgroup_iff _ _).2 fun z m => by
    obtain ⟨y, rfl⟩ := (h z).1 ((InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun s => by rw [← e, (mem_fixedField_iff _ _).1 m _ ⟨s, rfl⟩])
    exact σ.commutes y)
  exact ⟨s, fun z => (e s z).symm⟩
theorem exists_ringEquiv_extend_of_isAlgebraic {U Ω : Type} [Field U] [Field Ω] [Algebra U Ω] [IsAlgClosed Ω] (a : Algebra.IsAlgebraic U Ω) (A : U ≃+* U) : ∃ s : Ω ≃+* Ω, ∀ x, s (algebraMap U Ω x) = algebraMap U Ω (A x) :=
  have : IsAlgClosure U Ω := ⟨‹_›, a⟩
  ⟨_, IsAlgClosure.equivOfEquiv_algebraMap Ω Ω A⟩
set_option linter.unusedSectionVars false
variable {K0 K W Ω : Type} [Field K0] [CharZero K0] [Field K] [CharZero K] [Field W] [IsAlgClosed W] [Field Ω] [IsAlgClosed Ω] [Algebra K0 W] [Algebra K Ω]
variable (K) in
def dsK (J : W →+* Ω) (x : Ω) : Prop := ∀ s : Ω ≃ₐ[K] Ω, (∀ y, IsAlgebraic K y → s y = y) → (∀ z, s (J z) = J z) → s x = x
structure dsH (φ : K0 →+* K) (J : W →+* Ω) (t : W) : Prop where
  c : ∀ c, J (algebraMap K0 W c) = algebraMap K Ω (φ c)
  n : Transcendental K (J t)
  a : Algebra.IsAlgebraic K0⟮t⟯ W
  b : Algebra.IsAlgebraic K⟮J t⟯ Ω
  h : ∀ z c, IsAlgebraic K0 z → J z = algebraMap K Ω c → z ∈ Set.range (algebraMap K0 W)
  s : ∀ s : Ω ≃ₐ[K] Ω, (∀ z, IsAlgebraic K0 z → s (J z) = J z) → ∀ y, IsAlgebraic K y → s y = y
variable {φ : K0 →+* K} {J : W →+* Ω} {t : W} (H : dsH φ J t)
include H
theorem dsH.aj {z : W} (h : IsAlgebraic K0 z) : IsAlgebraic K (J z) := h.ringHom_of_comp_eq φ J φ.injective (RingHom.ext fun c => (H.c c).symm)
theorem dsH.cx : ∃ (ι : algebraicClosure K0 W →+* algebraicClosure K Ω) (U : IntermediateField (algebraicClosure K Ω) Ω) (J' : W →+* U), (∀ c, (ι c).1 = J c) ∧ Cx ι J' ∧ (∀ z, (J' z).1 = J z) ∧
    Algebra.IsAlgebraic U Ω ∧ AllPlacesRational (algebraicClosure K0 W) W := by
  have := (algebraicClosure.isAlgClosure K0 W).isAlgClosed
  have := H.a
  have := H.b
  let ι : algebraicClosure K0 W →+* algebraicClosure K Ω := (J.comp (algebraMap _ W)).codRestrict _ fun c => mem_algebraicClosure_iff.2 (H.aj (mem_algebraicClosure_iff.1 c.2))
  have a : Algebra.IsAlgebraic (algebraicClosure K0 W)⟮t⟯ W := hs_alg (L := K0⟮t⟯) (M := (algebraicClosure K0 W)⟮t⟯.restrictScalars K0) (adjoin_simple_le_iff.2 (mem_adjoin_simple_self (algebraicClosure K0 W) t))
  obtain ⟨J', c, e⟩ := AbsoluteGenusZero.exists_cx_lift_of_transcendental ι J (fun _ => rfl) _ rfl t a H.n.algebraicClosure
  exact ⟨ι, _, J', fun _ => rfl, c, e, hs_alg (L := K⟮J t⟯) (M := (adjoin (algebraicClosure K Ω) (Set.range J)).restrictScalars K) (adjoin_simple_le_iff.2 (subset_adjoin (algebraicClosure K Ω) _ ⟨t, rfl⟩)),
    rational_residue_of_isAlgebraic _ W t a⟩
theorem dsH.kb {z : W} : IsAlgebraic K (J z) ↔ IsAlgebraic K0 z := ⟨fun h => by_contra fun n => by
  obtain ⟨ι, U, J', -, c, e, -⟩ := H.cx
  have := (algebraicClosure.isAlgClosure K Ω).isAlgClosed
  exact AbsoluteGenusZero.transcendental_map_constantExtension c (Transcendental.algebraicClosure n) (isAlgebraic_iff.2 (e z ▸ h.tower_top _)), H.aj⟩
theorem dsH.ext (σ : W ≃ₐ[K0] W) : ∃ s : Ω ≃ₐ[K] Ω, ∀ z, s (J z) = J (σ z) := by
  obtain ⟨ι, U, J', i, c, e, a, -⟩ := H.cx
  have : IsGalois K0 (algebraicClosure K0 W) := IsAlgClosure.isGalois _ _
  have : IsGalois K (algebraicClosure K Ω) := IsAlgClosure.isGalois _ _
  obtain ⟨τ, ht⟩ : ∃ τ : algebraicClosure K0 W ≃ₐ[K0] algebraicClosure K0 W, ∀ c, σ (algebraMap _ W c) = algebraMap _ W (τ c) := ⟨σ.restrictNormal _, fun c => (σ.restrictNormal_commutes _ c).symm⟩
  obtain ⟨g, hg⟩ := exists_algEquiv_extending_of_compositum (M := K0) (M' := K) ι (fun z => ⟨fun ⟨y, o⟩ => (H.h z y (mem_algebraicClosure_iff.1 z.2) ((i z).symm.trans (congrArg Subtype.val o).symm)).imp fun _ o => Subtype.ext o,
    by rintro ⟨y, rfl⟩; exact ⟨φ y, Subtype.ext ((i _).trans (H.c y)).symm⟩⟩) τ
  obtain ⟨A, a1, a2⟩ := AbsoluteGenusZero.exists_ringAut_extending c σ.toRingEquiv τ g.toRingEquiv τ.surjective ht fun c => (hg c).symm
  obtain ⟨s, q⟩ := exists_ringEquiv_extend_of_isAlgebraic a A
  have w : ∀ y, s (algebraMap K Ω y) = algebraMap K Ω y := fun y => by
    have := q (algebraMap _ U (algebraMap K (algebraicClosure K Ω) y))
    rw [a2, show g.toRingEquiv _ = _ from g.commutes y] at this
    exact this
  refine ⟨.ofRingEquiv (f := s) w, fun z => ?_⟩
  rw [← e, ← e]
  exact (q _).trans (congrArg Subtype.val (a1 z))
variable {F : IntermediateField K Ω} {E : IntermediateField K0 W} (m : ∀ z, z ∈ E ↔ J z ∈ F) (u : J t ∈ F)
include m u
variable (k : ∀ x ∈ F, dsK K J x)
include k
end ProPGrothendieck.Birational₂
