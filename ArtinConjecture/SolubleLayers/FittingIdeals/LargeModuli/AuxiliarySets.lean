import ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
import ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
namespace ArtinSoluble.R.Moduli
open Setting
variable {p : ℕ} [Fact p.Prime] (D : Setting p) {S Q Q' Z : Set (Place p)}

structure Fresh (Z Q : Set (Place p)) : Prop where
  primeSet : IsPrimeSet D.K Q
  mem : ∀ w ∈ Q, D.Good w ∧ w.IsDeep D.K ∧ ∀ g : 𝔾 p, g • w ∉ Z

variable {D}

theorem Fresh.union (h : Fresh D Z Q) (h' : Fresh D Z Q') : Fresh D Z (Q ∪ Q') :=
  ⟨h.1.union h'.1, fun w hw => hw.elim (h.2 w) (h'.2 w)⟩

theorem Fresh.anti (h : Fresh D Z Q) (hS : S ⊆ Z) : Fresh D S Q :=
  ⟨h.1, fun w hw => ⟨(h.2 w hw).1, (h.2 w hw).2.1, fun g e => (h.2 w hw).2.2 g (hS e)⟩⟩

theorem Fresh.notMem (h : Fresh D Z Q) {w} (hw : w ∈ Q) : w ∉ Z := by simpa using (h.2 w hw).2.2 1

theorem Fresh.isGoodModulus (h : Fresh D Z Q) (hS : D.IsGoodModulus S) : D.IsGoodModulus (S ∪ Q) :=
  ⟨⟨hS.toIsLevel.union h.1, hS.R_subset.trans Set.subset_union_left⟩,
    fun w hw hp => hw.elim (hS.good w · hp) fun e => (h.2 w e).1,
    fun w hw hp => hw.elim (hS.deep w · hp) fun e => (h.2 w e).2.1⟩

theorem Fresh.exists_cStable (h : Fresh D Z Q) : ∃ Q', Q ⊆ Q' ∧ Fresh D Z Q' ∧ D.CStable Q' := by
  have hP := isPrimeSet_primesOf D.Kc.toSubgroup h.1.finite
  refine ⟨primesOf D.Kc Q, fun w hw => ⟨w, hw, 1, one_mem _, one_smul _ _⟩, ⟨hP.mono D.setting_le_conjugationFixedField, ?_⟩,
    hP.stable _ D.conjugation_mem_conjugationFixedField⟩
  rintro _ ⟨w, hw, g, hg, rfl⟩
  have hF := D.basicData_Kc_le_F hg
  refine ⟨(D.good_smul hF).2 (h.2 w hw).1, (h.2 w hw).2.1.conj fun x => ⟨fun e => ?_, D.conj_mem_K hF⟩,
    fun g' => mul_smul g' g w ▸ (h.2 w hw).2.2 _⟩
  simpa [mul_assoc] using D.conj_mem_K (inv_mem hF) e

theorem _root_.ArtinSoluble.R.Setting.IsGoodModulus.exists_cStable (hS : D.IsGoodModulus S) :
    ∃ S', S ⊆ S' ∧ D.IsGoodModulus S' ∧ D.CStable S' := by
  obtain ⟨Q, h1, h2, h3⟩ := Fresh.exists_cStable (D := D) (Z := ∅) ⟨hS.toIsPrimeSet.diff (isLevel_pPlaces _).stable,
    fun w hw => ⟨hS.good w hw.1 hw.2, hS.deep w hw.1 hw.2, fun _ => id⟩⟩
  refine ⟨_, Set.subset_union_left, h2.isGoodModulus hS, fun w hw => ?_⟩
  by_cases hp : w ∈ pPlaces p
  · exact .inl (hS.pPlaces_subset (by simpa))
  · exact .inr (h3 w (hw.elim (fun e => h1 ⟨e, hp⟩) id))

theorem finite_union (h : (Place.char '' Z).Finite) (h' : (Place.char '' Q).Finite) : (Place.char '' (Z ∪ Q)).Finite :=
  Set.image_union _ _ _ ▸ h.union h'

variable (D)

theorem rich_isNontrivialInGamma : Aux.Rich D.K.toSubgroup {g | D.IsNontrivialInGamma g} := by
  obtain ⟨t, ht⟩ := exists_ne (1 : D.Γ)
  obtain ⟨g, -, hg, rfl⟩ := D.exists_toΓ_eq t
  refine (Aux.Generates.compl (M := D.toΓ.toMonoidHom.ker.map (Subgroup.subtype _)) fun h => ?_).mono
    fun x hx hK => ⟨hK.1, fun e => hx ⟨⟨x, hK.1⟩, e, rfl⟩⟩
  obtain ⟨x, hx, e⟩ := h ⟨g.2, hg⟩
  exact ht (Subtype.ext e ▸ hx)

theorem exists_fresh_nonempty (hZ : (Place.char '' Z).Finite) : ∃ Q, Fresh D Z Q ∧ Q.Nonempty := by
  obtain ⟨t, ht⟩ := exists_ne (1 : D.Γ)
  obtain ⟨g, -, hg, rfl⟩ := D.exists_toΓ_eq t
  have hT := (isLevel_pPlaces D.K.toSubgroup).union (isPrimeSet_primesOf _ hZ)
  obtain ⟨q, hq, -, -, hav, hr, he, -⟩ := chebotarev hT.toIsPrimeSet g.2 Set.countable_empty
  have hp := hq.moving.not_mem_pPlaces
  have h1 := congrArg (D.clToΓ hT.pPlaces_subset) ((cl_coe (g⁻¹ * ⟨q.φ, hq.isFrob.1⟩)).symm.trans (cl_eq_one_of_mem_ramKer hr))
  rw [clToΓ_toCl, map_one, map_mul, map_inv, inv_mul_eq_one] at h1
  refine ⟨_, ⟨Place.isPrimeSet_prime _ q.w, ?_⟩, _, Place.mem_prime_self _ _⟩
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨(D.good_smul (D.K_le_F hk)).2 ⟨hp, _, hq.isFrob.mem_D, hq.isFrob.1, h1 ▸ ht⟩,
    ((hq.isFrob.isDeep_iff hp).2 (he.trans hg)).smul hk,
    fun x e => hav (x * k) (.inr ⟨_, e, 1, one_mem _, by simp [mul_smul]⟩)⟩

end ArtinSoluble.R.Moduli
