import ArtinConjecture.SolubleLayers.BoundaryPoints.Setting
import ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP
import ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.LocalRank
noncomputable section
namespace ArtinSoluble.D
open PadicHodge (Γ Qp)
open Lines
variable {p : ℕ} [Fact p.Prime]

theorem isLoc_dec (B : Z.Base p) (g : GQ) : IsLoc (B.place g) (B.dec g) :=
  ⟨⟨B.emb g, fun s x => by rw [B.toAbsoluteGalois_decomposition_eq_local, B.emb_loc]⟩, B.dec_injective g,
    (Set.range_subset_iff.2 (B.dec_mem_D g)).antisymm fun _ => B.exists_dec g⟩

def conjLoc (g : 𝔾 p) (loc : Γ p →ₜ* 𝔾 p) : Γ p →ₜ* 𝔾 p :=
  ⟨(MulAut.conj g).toMonoidHom.comp loc.toMonoidHom, show Continuous fun s => g * loc s * g⁻¹ by fun_prop⟩

@[simp] theorem conjLoc_apply (g : 𝔾 p) (loc : Γ p →ₜ* 𝔾 p) (s) : conjLoc g loc s = g * loc s * g⁻¹ := rfl

namespace IsLoc
variable {w : Place p} {loc : Γ p →ₜ* 𝔾 p} (h : IsLoc w loc)
include h

theorem mem_D (s) : loc s ∈ w.D := h.range.le ⟨s, rfl⟩
theorem surj {x} (hx : x ∈ w.D) : ∃ s, loc s = x := h.range.ge hx

theorem smul (g : 𝔾 p) : IsLoc (g • w) (conjLoc g loc) := by
  obtain ⟨j, hj⟩ := h.emb
  exact ⟨⟨j.comp ((toAbsoluteGalois p g).symm : Qb →+* Qb), fun s x => by simp [hj]⟩, (MulAut.conj g).injective.comp h.injective,
    (Set.range_subset_iff.2 fun s => by simpa using h.mem_D s).antisymm fun x hx =>
      (h.surj (Place.mem_D_smul.1 hx)).imp fun s e => by simp [e, mul_assoc]⟩

theorem exists_res : ∃ j : Qb →+* Qp p, ∀ s, toAbsoluteGalois p (loc s) = PadicHodge.res j s :=
  h.emb.imp fun j hj s => AlgEquiv.ext fun x => j.injective ((hj s x).symm.trans (PadicHodge.res_spec j s x).symm)

theorem eps (s) : ArtinSoluble.eps p (loc s) = cyclotomicCharacter (Qp p) p s.toRingEquiv := by
  obtain ⟨j, hj⟩ := h.exists_res
  change cyclotomicCharacter Qb p (toAbsoluteGalois p (loc s)).toRingEquiv = _
  rw [hj]
  exact Units.ext (Subtype.ext ((algebraMap ℚ_[p] (Qp p)).injective ((PadicHodge.trans p).eps j s)))

theorem toGQ_loc_injective : Function.Injective fun s => toAbsoluteGalois p (loc s) := by
  obtain ⟨j, hj⟩ := h.exists_res
  simpa only [hj] using ((PadicHodge.trans p).inj j).1

theorem exists_inducedPlace : ∃ v : QPlace, v.char = p ∧ (∀ x, x ∈ v.D ↔ ∃ s, toAbsoluteGalois p (loc s) = x) ∧
    ∀ s, toAbsoluteGalois p (loc s) ∈ v.I ↔ PadicHodge.Deg s 0 0 := by
  obtain ⟨j, hj⟩ := h.exists_res
  obtain ⟨P, m, c, i⟩ := (PadicHodge.trans p).ind j
  simp only [hj, QPlace.D_eq]
  exact ⟨⟨P, m⟩, QPlace.char_eq_of_mem Fact.out c,
    fun x => (SetLike.ext_iff.1 ((PadicHodge.trans p).range _ _ i) x).symm, fun s => (PadicHodge.trans p).ine _ _ s i⟩

def equiv (K : LimitField p) : K.toSubgroup.comap loc.toMonoidHom ≃ₜ* ↥(w.D ⊓ K.toSubgroup) :=
  have : CompactSpace (K.toSubgroup.comap loc.toMonoidHom) :=
    isCompact_iff_compactSpace.1 (K.isClosed.preimage loc.continuous).isCompact
  .mk' (Continuous.homeoOfEquivCompactToT2
    (f := .ofBijective (fun s : K.toSubgroup.comap loc.toMonoidHom => ⟨loc s, h.mem_D s, s.2⟩)
      ⟨fun _ _ e => Subtype.ext (h.injective congr($e.1)), by
        rintro ⟨x, a, b⟩; obtain ⟨s, rfl⟩ := h.surj a; exact ⟨⟨s, b⟩, rfl⟩⟩)
    ((loc.continuous.comp continuous_subtype_val).subtype_mk _))
    fun a b => Subtype.ext (map_mul loc a.1 b.1)

end IsLoc

namespace Local
variable {D : Fields p} (L : D.TotallyRealLayer) {g : 𝔾 p} {s t : Γ p}

theorem K_le_𝔨 (D : Fields p) : D.K ≤ D.𝔨 := fun _ h => D.le_𝔨 ⟨D.K_le_F h, D.K_le_E h⟩

end Local
end ArtinSoluble.D
