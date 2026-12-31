import ArtinConjecture.AllFields.PadicFamilies.Soluble.Obstruction.AuxiliaryPrimes
import ArtinConjecture.AllFields.Monodromy.FiniteGeneration
noncomputable section
namespace ArtinAllFields.SL.SolubleObstruction
open ArtinSoluble ArtinSoluble.CA Gal Framed IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : ArtinAllFields.Fld E} {n : ℕ} {v : F.Prime} {H H' Z : Type} [Group H] [Group H'] [CommGroup Z] {r s : F.G → H}

variable (v r) in
structure LocHom : Prop where
  sm : DiscreteCohomology.SmoothOn v.place.D r
  mul : ∀ g ∈ Dec v, ∀ h ∈ Dec v, r (g * h) = r g * r h

theorem LocHom.map (h : LocHom v r) (f : H →* H') : LocHom v fun g => f (r g) :=
  ⟨h.1.comp₂ h.1 fun a _ => f a, fun a ha b hb => by rw [h.2 a ha b hb, map_mul]⟩

def LocHom.hom (h : LocHom v r) : v.D →* H := .mk' (fun g => r ⟨g, g.2.2⟩) fun a b => h.2 ⟨a, a.2.2⟩ a.2.1 ⟨b, b.2.2⟩ b.2.1

theorem LocHom.const (h : LocHom v r) : IsLocallyConstant h.hom := by
  obtain ⟨U, e⟩ := h.1
  refine (IsLocallyConstant.iff_exists_open _).2 fun a => ⟨{b | (a⁻¹ * b).1 ∈ U}, U.isOpen'.preimage (by fun_prop), by simp, fun b hb => ?_⟩
  exact mul_inv_cancel_left a b ▸ e ⟨a, a.2.2⟩ ⟨_, (a⁻¹ * b).2.2⟩ a.2.1 (a⁻¹ * b).2.1 hb

theorem LocHom.of (c : IsLocallyConstant fun g : v.D => r ⟨g, g.2.2⟩) (mul : ∀ g ∈ Dec v, ∀ h ∈ Dec v, r (g * h) = r g * r h) : LocHom v r := by
  obtain ⟨V, hV, s⟩ := (mem_nhds_subtype _ _ _).1 (c.eventually_eq 1)
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 hV)
  refine ⟨⟨U, fun a u ha hu m => ?_⟩, mul⟩
  rw [mul a ha u hu, show r u = r 1 from @s ⟨u, hu, u.2⟩ (interior_subset (s := V) (hU m)), ← mul a ha 1 (one_mem _), mul_one]

theorem LocHom.eq (hr : LocHom v r) (hs : LocHom v s) (d : Deep v) (a : r (tau v) = s (tau v)) (b : r (frob v) = s (frob v)) {g} (hg : g ∈ Dec v) : r g = s g := by
  obtain ⟨⟨x, _⟩, e, rfl : x = g⟩ := d.marked.1.D_le (H := (hr.hom.eqLocus hs.hom).map v.D.subtype)
    ((v.place.isClosed_D.inter F.K.isClosed).isClosedMap_subtype_val _ ⟨hr.const.prodMk hs.const {x | x.1 ≠ x.2}⟩)
    ⟨⟨_, tau_mem d.not_wild, (tau v).2⟩, a, rfl⟩ ⟨⟨_, frob_mem v, (frob v).2⟩, b, rfl⟩ ⟨hg, g.2⟩
  exact e

theorem exists_cl [TopologicalSpace Z] [IsFiniteZpModule p Z] (f : v.D →ₜ* Z) : ∃ G : v.H →ₜ* Z, ∀ g : v.D, G (cl v.D .univ g) = f g := by
  simp only [cl_coe]
  exact Cl.exists_lift (fun a ha => (not_forall.1 (mt (IsFiniteZpModule.eq_one (p := p)) ha)).imp fun U h => ⟨h, IsFiniteZpModule.exists_pow_mem U⟩) f fun _ h => (h trivial).elim

end ArtinAllFields.SL.SolubleObstruction
