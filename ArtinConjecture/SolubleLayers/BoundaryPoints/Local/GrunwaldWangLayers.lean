import ArtinConjecture.SolubleLayers.BoundaryPoints.Local.LocalGroups
import ArtinConjecture.SolubleLayers.PadicPeriods.Weights
import Functoriality.SmallRank.Parts.Part03
noncomputable section
namespace ArtinSoluble.D.Local
open PadicHodge (Γ Qp)
variable {p : ℕ} [hp : Fact p.Prime] {D : Fields p}

theorem exists_global {w : Place p} {loc : Γ p →ₜ* 𝔾 p} (h : IsLoc w loc) {F : LimitField p}
    (hF : IsFixedField F.toSubgroup) {H : Subgroup (Γ p)} (hH : ∀ s, s ∈ H ↔ loc s ∈ F)
    (f : H →* Multiplicative (ZMod p)) (o : IsOpen (f.ker : Set H)) :
    ∃ ξ : F.toSubgroup →* Multiplicative (ZMod p), IsOpen (ξ.ker : Set F.toSubgroup) ∧
      (∀ x : F.toSubgroup, toAbsoluteGalois p x = 1 → ξ x = 1) ∧ ∀ s : H, ξ ⟨loc s, (hH s).1 s.2⟩ = f s := by
  classical
  obtain ⟨M, oM, eM⟩ := R.Setting.Aux.exists_comap hF
  obtain ⟨k, fd, rfl⟩ := GQ.exists_field oM
  have m : ∀ g, toAbsoluteGalois p g ∈ CharactersWithLocalConditions.Gal k ↔ g ∈ F := SetLike.ext_iff.1 eM
  have : NumberField k := { to_finiteDimensional := fd }
  obtain ⟨v, -, hD, -⟩ := h.exists_inducedPlace
  simp only [QPlace.D_eq] at hD
  let r := (toAbsoluteGalois p).comp loc
  let e : H ≃* AutomorphyLiftingStatement.loc k v.ideal := .ofBijective ((r.toMonoidHom.comp H.subtype).codRestrict (AutomorphyLiftingStatement.loc k v.ideal)
    fun s => ⟨(hD _).2 ⟨s, rfl⟩, (m _).2 ((hH s).1 s.2)⟩)
    ⟨fun _ _ e => Subtype.ext (h.toGQ_loc_injective congr($e.1)), by
      rintro ⟨x, a, b⟩; obtain ⟨s, rfl⟩ := (hD x).1 a; exact ⟨⟨s, (hH s).2 ((m _).1 b)⟩, rfl⟩⟩
  obtain ⟨O, oO, hO⟩ := (((map_continuous r).isClosedEmbedding h.toGQ_loc_injective).isEmbedding.comp
    Topology.IsEmbedding.subtypeVal).isOpen_iff.1 o
  obtain ⟨N₀, f₀, h₀⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb O).1 (oO.mem_nhds (by simpa using hO.ge f.ker.one_mem))
  obtain ⟨ξ, N, fN, hN, -, hξ⟩ := PolarisedDeformation.hg.grunwald_character_trivial_at_real_places k hp.out {v.ideal} (by simp [PolarisedDeformation.GreenbergWilesCohomology.Reps, v.isMaximal])
    (Function.update 1 v.ideal (f.comp e.symm.toMonoidHom)) (fun _ => N₀) (fun _ => f₀) (by
      intro Q hQ g hg
      obtain rfl := Finset.mem_singleton.1 hQ
      obtain ⟨s, rfl⟩ := e.surjective g
      simpa using (Set.ext_iff.1 hO s).1 (h₀ hg))
  refine ⟨ξ.comp (((toAbsoluteGalois p).toMonoidHom.comp (Subgroup.subtype _)).codRestrict _ fun x => (m _).2 x.2),
    Subgroup.isOpen_mono (H₁ := N.fixingSubgroup.comap ((toAbsoluteGalois p).toMonoidHom.comp (Subgroup.subtype _)))
      (fun x hx => hN _ hx) (N.fixingSubgroup_isOpen.preimage ((toAbsoluteGalois p).continuous.comp continuous_subtype_val)),
    fun x hx => hN _ (show toAbsoluteGalois p x ∈ _ from hx ▸ one_mem _), fun s => ?_⟩
  exact (hξ _ (Finset.mem_singleton_self _) (e s)).trans (by simp)

theorem index_ker {G : Type} [Group G] (f : G →* Multiplicative (ZMod p)) {g : G} (h : f g ≠ 1) : f.ker.index = p :=
  (hp.out.eq_one_or_self_of_dvd _ (by simpa [Subgroup.index_ker] using f.range.card_subgroup_dvd_card)).resolve_left
    fun e => h ((Subgroup.index_eq_one.1 e).ge (Subgroup.mem_top g))

end ArtinSoluble.D.Local
