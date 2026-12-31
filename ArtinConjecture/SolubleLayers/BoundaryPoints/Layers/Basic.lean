import ArtinConjecture.SolubleLayers.BoundaryPoints.Torus
import ArtinConjecture.SolubleLayers.FittingIdeals.BasicData

noncomputable section
namespace ArtinSoluble.D.LayerAuxiliary
open PadicHodge (Qp)
variable {p : ℕ} [hp : Fact p.Prime] {D : Fields p} (L : D.TotallyRealLayer) {L' : D.TotallyRealLayer} {g : 𝔾 p}

theorem mem_K (h : g ∈ D.K) (k : g ∈ D.Ω) : g ∈ L.K := ⟨h, D.Ω_le _ L.reach k⟩

variable (D) in
theorem isConj : IsConj D.K D.g₀ := by
  have f : D.g₀ ∈ D.F := D.Ω_galois.le D.g₀_mem
  refine ⟨fun x => ⟨fun h => by simpa [mul_assoc] using D.conj_mem_K (inv_mem f) h, D.conj_mem_K f⟩,
    fun h => ?_, D.g₀_good.1, D.eps_g₀⟩
  have : Fact (2 < p) := ⟨by have := D.seven_le; omega⟩
  exact ZMod.neg_one_ne_one (n := p) (by simpa [D.eps_g₀] using D.eps_K _ h)

theorem eps_eq_one_of_toGQ_eq_one (h : toAbsoluteGalois p g = 1) : eps p g = 1 := by
  rw [eps, ContinuousMonoidHom.comp_toFun, h, map_one]

omit hp in
theorem exists_field {K : LimitField p} (U : Subgroup K.toSubgroup) (h : IsOpen (U : Set K.toSubgroup)) :
    ∃ M : LimitField p, ∀ g : K.toSubgroup, ↑g ∈ M ↔ g ∈ U :=
  ⟨⟨U.map (Subgroup.subtype _), K.isOpen.isOpenMap_subtype_val _ h⟩, fun _ => Subtype.val_injective.mem_set_image⟩

variable {L}

theorem exists_gal (h : L.Abelian L') : ∃ (Δ : Type) (_ : CommGroup Δ) (_ : Fintype Δ) (π : L.G →* Δ),
    Function.Surjective π ∧ (∀ g, π g = 1 ↔ ↑g ∈ L'.K) ∧ Nat.card Δ = L'.K.toSubgroup.relIndex L.K := by
  let N := L'.K.toSubgroup.subgroupOf L.K
  have : N.Normal := ⟨fun x hx g => by
    have := mul_mem (h.comm g g.2 x x.2) (show ↑x ∈ L'.K from hx)
    rwa [inv_mul_cancel_right] at this⟩
  exact ⟨L.G ⧸ N, { (inferInstance : Group (L.G ⧸ N)) with
      mul_comm := QuotientGroup.forall_mk.2 fun a => QuotientGroup.forall_mk.2 fun b =>
        commutatorElement_eq_one_iff_mul_comm.1 ((QuotientGroup.eq_one_iff (a * b * a⁻¹ * b⁻¹)).2 (h.comm a a.2 b b.2)) },
    .ofFinite _, QuotientGroup.mk' N, QuotientGroup.mk'_surjective N, QuotientGroup.eq_one_iff, rfl⟩

theorem ncard (h : L.Abelian L') : (L.chars L').ncard = L'.K.toSubgroup.relIndex L.K := by
  obtain ⟨Δ, _, _, π, o, k, c⟩ := exists_gal h
  have : L.chars L' = Set.range fun η : Δ →* (Qp p)ˣ => η.comp π := by
    refine Set.ext fun η => ⟨fun e => ⟨π.liftOfSurjective o ⟨η, fun g hg => e g ((k g).1 hg)⟩,
      MonoidHom.liftOfRightInverse_comp ..⟩, ?_⟩
    rintro ⟨η, rfl⟩ g hg; simp [(k g).2 hg]
  rw [this, Set.ncard_range_of_injective fun _ _ => (MonoidHom.cancel_right o).1, ← c]
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Δ (Qp p)

variable (L L') in
theorem relIndex_ne : L'.K.toSubgroup.relIndex L.K ≠ 0 :=
  Subgroup.FiniteIndex.index_ne_zero (H := L'.K.toSubgroup.subgroupOf L.K)

theorem finite (h : L.Abelian L') : (L.chars L').Finite := Set.finite_of_ncard_ne_zero (ncard h ▸ relIndex_ne L L')

end ArtinSoluble.D.LayerAuxiliary
