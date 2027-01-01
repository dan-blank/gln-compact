import ArtinConjecture.SolubleLayers.LinearMethod.Families.RankOne.HalvesCoefficientChange
import ArtinConjecture.SolubleLayers.LinearMethod.Blocks.BoundaryNeighbourhoods
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.PrincipalUnits
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Galois.LocalClassFieldTheory
noncomputable section
namespace ArtinSoluble.L.CharacterCase
open C Filter Topology IsLocalRing Iwasawa HalfMap
variable {p : ℕ} [Fact p.Prime] {B : Base p} {K : LimitField p} {g : 𝔾 p} {A R G G' : Type} [CommRing A] [CA.IsCNL A] [PComplete p A]
  [CommRing R] [CA.IsCNL R] [PComplete p R] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup G'] [TopologicalSpace G'] [IsFiniteZpModule p G']

variable {Fr : Blk.Frame (B.fld K g)} {D : Blk.Bd Fr} {E : Edge p G} {E' : Edge p G'} {φ : G →ₜ* G'} {j : Blk.Unr p →+* A}

theorem HalfMap.exists_push {π} (H : Halves D E π j) (h : E.IsHom E' φ) (f : A →+* R) [IsLocalHom f] {π'} (eq : φ.comp π = π') :
    ∃ H' : Halves D E' π' (f.comp j), ∀ σ, H'.c σ = (H.c σ).mapRange (Edge.map h f) (map_zero _) := by
  classical
  subst eq
  have : CA.IsCNL (Iwasawa A G) := {}
  have : CA.IsCNL (Iwasawa R G') := {}
  obtain ⟨k, _, hk⟩ : ∃ k : Iwasawa A G →+* Iwasawa R G', IsLocalHom k ∧ ∀ a, k a = push R φ (mapCoeff G f a) :=
    ⟨(push R φ).toRingHom.comp (mapCoeff G f), ⟨fun a u => .of_map (mapCoeff G f) _ (.of_map (push R φ) _ u)⟩, fun _ => rfl⟩
  have un : (locUniv A π).map k = locUniv R (φ.comp π) := MonoidHom.ext fun _ => Matrix.ext fun _ _ => by simp [locUniv, hk]
  obtain ⟨d, loc, e, he⟩ := H.det
  have c : IsCont (Iwasawa A G) fun g => (univChar A G g).1 := isCont_char_iff.2 fun n => by
    obtain ⟨U, hU⟩ := adicCont_univChar G _ (PComplete.mem_maximalIdeal p A) n
    rw [Iwasawa.maximalIdeal_eq]; exact mem_of_superset U.mem_nhds_one hU
  refine ⟨⟨H.n, fun l g => k (H.z l g), fun σ l => Edge.map h f (H.m σ l),
    fun σ => (H.c σ).mapRange (Edge.map h f) (map_zero _), fun l => un ▸ map_mem_cocycleFam_map (H.memCocycleFam l) _,
    fun σ l => Edge.isOver_map _ _ (H.over_m σ l), fun σ g => ?_, fun σ g m => ?_, fun σ τ => ?_,
    ⟨k ∘ d, un ▸ locDet_map (fun _ _ => (c.comp π.continuous).congr fun g => by simp [locUniv]) loc _,
      Units.map k.toMonoidHom e, fun g => ?_⟩, fun F _ _ _ _ ι pt hj => ?_⟩, fun _ => rfl⟩
  · rw [Finsupp.mapRange_apply]; exact Edge.isOver_map _ _ (H.over_c σ g)
  · exact H.comm σ g (Finsupp.support_mapRange m)
  · simpa [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index, map_finsuppSum, hk] using congrArg (Edge.map h f) (H.dual σ τ)
  · refine Eq.trans ?_ ((congrArg (Edge.map h f) (he g)).trans (by simp [hk]))
    rw [Gal.map_app]; exact congrArg₂ _ (funext fun _ => by simp [hk]) (funext fun a => by cases a <;> simp)
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) F
  filter_upwards [(h.tendsto F).eventually (H.val F _ (pt.comp f) hj),
    eventually_all.2 fun σ => eventually_all.2 fun l => E.val_map (C := F) pt h f (H.over_m σ l)] with χ a b δ e
  simpa only [b, hk, pt.ev_push (p := p), ev_mapCoeff (p := p)] using a δ e

variable (B K g) in
theorem HalfMap.exists_equiv : ∃ e : (B.fld K g).fixingSubgroup ≃ₜ* ↥((B.place g).D ⊓ K.toSubgroup), ∀ s, (e s).1 = B.dec g s := by
  let f := ((B.dec g).toMonoidHom.comp (B.fld K g).fixingSubgroup.subtype).codRestrict ((B.place g).D ⊓ K.toSubgroup) fun s => ⟨B.mem_D.2 ⟨s, rfl⟩, (B.loc K g s).2⟩
  let e := MulEquiv.ofBijective f ⟨fun _ _ q => Subtype.ext (B.dec_injective _ (congrArg Subtype.val q)),
    fun x => (B.mem_D.1 x.2.1).elim fun s e => ⟨⟨s, (B.fixingSubgroup_fld K g).ge (show B.dec g s ∈ K.toSubgroup from e ▸ x.2.2)⟩, Subtype.ext e⟩⟩
  have : CompactSpace (B.fld K g).fixingSubgroup := isCompact_iff_compactSpace.1 (B.fld K g).fixingSubgroup_isClosed.isCompact
  have c : Continuous e.toEquiv := ((B.dec _).continuous.comp continuous_subtype_val).subtype_mk _
  exact ⟨⟨e, c, c.continuous_symm_of_equiv_compact_to_t2⟩, fun _ => rfl⟩

variable {κ : Type} [CommRing κ] {π : (B.fld K g).fixingSubgroup →ₜ* G} (H : Halves D E π j) (f : E.𝔸 A →+* κ) (ρ : MatRep K.toSubgroup Unit κ)

end ArtinSoluble.L.CharacterCase
