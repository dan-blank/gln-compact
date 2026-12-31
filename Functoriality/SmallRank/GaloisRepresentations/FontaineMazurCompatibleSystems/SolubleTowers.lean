import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Hypotheses
import Functoriality.SmallRank.NumberFields.Towers.CMFields
import Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Statement
import Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.GrothendieckQuasiUnipotence
import Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.TameCharacters
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.SolubleExtensionTower
open PolarisedDeformation PolarisedDeformation.ke

theorem tower_sup_of_solubleStep {L₀ E : Fld} (h0 : Fd L₀) (hfd : ∀ L k : Fld, FieldTower₃ L₀ L → k ≤ E → Fd (L ⊔ k))
    (ram : ∀ P : Ideal Zb, P.IsMaximal → Spl L₀ P ∨ Ine P ≤ Gal E) :
    ∀ (N : ℕ) (F L : Fld), ((Gal E).subgroupOf (Gal F)).index = N → SolStep F E → F ≤ L →
      FieldTower₃ L₀ L → FieldTower₃ L₀ (L ⊔ E) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro F L hN S hFL tL
  obtain ⟨le, fd, nm, sol⟩ := S
  haveI := fd
  haveI := nm
  haveI := sol
  have := WeilDeligneTheory.finiteIndex_gal_of_finiteDimensional E
  have fL : Fd L := (fieldTower_isUnramifiedCMField_and_le tL h0).1
  by_cases c : Nontrivial (Gal F ⧸ (Gal E).subgroupOf (Gal F))
  swap
  · have : (Gal E).subgroupOf (Gal F) = ⊤ := by simpa [QuotientGroup.nontrivial_iff] using c
    have eF : E ≤ F := fun a ha => mem_of_fixed fun g hg =>
      CharactersWithLocalConditions.mem_Gal.1 (Subgroup.subgroupOf_eq_top.1 this hg) a ha
    rw [sup_eq_left.2 (eF.trans hFL)]
    exact tL
  obtain ⟨d, f, s, hd, hs⟩ := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.ex_zmod (Γ := Gal F ⧸ (Gal E).subgroupOf (Gal F))
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective s
  let x := f.comp (QuotientGroup.mk' ((Gal E).subgroupOf (Gal F)))
  let H : Subgroup G := x.ker.map (Gal F).subtype
  have l1 : Gal E ≤ H := fun g hg => ⟨⟨g, Gal_anti le hg⟩, by
    show f _ = 1
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff (N := (Gal E).subgroupOf (Gal F)) _).2 hg,
      map_one], rfl⟩
  have hH : IsOpen (H : Set G) := Subgroup.isOpen_mono l1 (isOpen_Gal E)
  let k : Fld := IntermediateField.fixedField H
  have e : Gal k = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen hH⟩
  have l2 : Gal k ≤ Gal F := e ▸ Subgroup.map_subtype_le _
  have a2 : k ≤ E := fun a ha => mem_of_fixed fun g hg => CharactersWithLocalConditions.mem_Gal.1 (e ▸ l1 hg) a ha
  have mk : ∀ g : Gal F, x g = 1 ↔ (g : G) ∈ Gal k := fun g => by
    rw [e]; exact ⟨fun h => ⟨g, h, rfl⟩, fun ⟨y, h, e⟩ => Subtype.ext e ▸ h⟩
  haveI : Fact d.Prime := ⟨hd⟩
  have fk : FiniteDimensional ℚ k := FiniteDimensional.of_injective
    (IntermediateField.inclusion a2).toLinearMap (IntermediateField.inclusion_injective a2)
  have tL' : FieldTower₃ L₀ (L ⊔ k) := by
    let ξ : G → Multiplicative (ZMod d) := WeilDeligneTheory.R.ext1 (H := Gal F) fun g => x g
    have hξ : ∀ g (hg : g ∈ Gal F), ξ g = x ⟨g, hg⟩ := fun g hg => WeilDeligneTheory.R.ext1_mem _ hg
    have hGL : ∀ {g}, g ∈ Gal L → g ∈ Gal F := fun hg => Gal_anti hFL hg
    by_cases triv : ∀ g ∈ Gal L, ξ g = 1
    · have : k ≤ L := fun a ha => mem_of_fixed fun g hg =>
        CharactersWithLocalConditions.mem_Gal.1 ((mk ⟨g, hGL hg⟩).1 ((hξ g (hGL hg)).symm.trans (triv g hg))) a ha
      rw [sup_eq_left.2 this]
      exact tL
    push Not at triv
    obtain ⟨g, hg, hne⟩ := triv
    have ha : Multiplicative.toAdd (ξ g) ≠ 0 := fun h => hne (toAdd_eq_zero.1 h)
    have hom : IsHom (Gal L) ξ := fun a ha' b hb => by
      rw [hξ a (hGL ha'), hξ b (hGL hb), hξ _ (mul_mem (hGL ha') (hGL hb)), ← map_mul]
      rfl
    have fLk := hfd L k tL a2
    refine tL.tail ⟨d, fL, fLk, hd, le_sup_left,
      ⟨ξ, hom, fun y hy => ?_, g ^ (Multiplicative.toAdd (ξ g))⁻¹.val, pow_mem hg _, ?_⟩,
      fun P hP => ?_⟩
    · rw [mem_Gal_sup, hξ y (hGL hy), mk]
      exact ⟨fun h => ⟨hy, h⟩, fun h => h.2⟩
    · rw [hom_pow hom hg, ← ofAdd_toAdd (ξ g), ← ofAdd_nsmul, toAdd_ofAdd, nsmul_eq_mul,
        ZMod.natCast_zmod_val, inv_mul_cancel₀ ha]
    · rcases ram P hP with h | h
      · exact Or.inl (spl_of_tower tL fL h)
      · exact Or.inr fun y hy => mem_Gal_sup.2 ⟨hy.2, Gal_anti a2 (h hy.1)⟩
  have lt : ((Gal E).subgroupOf (Gal k)).index < N := by
    rw [← hN]
    have m := Subgroup.relIndex_mul_relIndex (Gal E) (Gal k) (Gal F) (Gal_anti a2) l2
    have i0 : (Gal E).relIndex (Gal F) ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
    have i1 : (Gal k).relIndex (Gal F) ≠ 1 := fun h => by
      have := (mk s).2 (Subgroup.relIndex_eq_one.1 h s.2)
      exact one_ne_zero (α := ZMod d) (hs.symm.trans this)
    show (Gal E).relIndex (Gal k) < (Gal E).relIndex (Gal F)
    rw [← m] at i0 ⊢
    exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero (left_ne_zero_of_mul i0))
      (Nat.one_lt_iff_ne_zero_and_ne_one.2 ⟨right_ne_zero_of_mul i0, i1⟩)
  have sk : SolStep k E := by
    obtain ⟨m, hm⟩ := sol
    rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective _), Subgroup.map_eq_bot_iff,
      QuotientGroup.ker_mk'] at hm
    exact WeilDeligneTheory.B.Sol.step ⟨fd, ⟨a2, fun g hg a ha => nm.conj_mem ⟨a, Gal_anti le ha⟩ ha ⟨g, l2 hg⟩⟩, m,
      fun g hg => hm (map_derivedSeries_le_derivedSeries (Subgroup.inclusion l2) m ⟨g, hg, rfl⟩)⟩
  have := ih _ lt k (L ⊔ k) rfl sk le_sup_right tL'
  rwa [sup_assoc, sup_eq_right.2 a2] at this

lemma K0_le_cyc (N n u : ℕ) : K0 N n u ≤ cyc N := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro y ⟨z, hz, rfl⟩
  have hz' : z ∈ cyc N := IntermediateField.subset_adjoin ℚ _ hz
  exact sum_mem fun j _ => pow_mem hz' _

end DworkFamily.SolubleExtensionTower
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily
namespace GaloisDataAscent
open PolarisedDeformation

lemma loc_eq {L L1 : Fld} {P : Ideal Zb} (le : L ≤ L1) (s : loc L P ≤ Gal L1) : loc L1 P = loc L P :=
  le_antisymm (BrauerDescentCMFields.loc_anti le P) fun _ hg => ⟨hg.1, s hg⟩

lemma cris_up {l n : ℕ} [Fact l.Prime] {L L1 : Fld} {P : Ideal Zb} {r : Rep n (Ol l)}
    (fd : FiniteDimensional ℚ L1) (e : loc L1 P = loc L P) (h : PadicHodge.D.cris n l L P r) :
    PadicHodge.D.cris n l L1 P r := by
  have h' : PadicHodge.cris n l L P r := h
  show PadicHodge.cris n l L1 P r
  unfold PadicHodge.cris PadicHodge.Loc PadicHodge.localGaloisComap at h' ⊢
  rw [e]
  exact ⟨⟨fd, h'.1.2⟩, h'.2⟩

lemma deRham_of_loc_eq {l n : ℕ} [Fact l.Prime] {L L1 : Fld} {P : Ideal Zb} {r : Rep n (Ol l)} {M : HodgeTateWeightFamily l}
    (fd : FiniteDimensional ℚ L1) (e : loc L1 P = loc L P) (h : PadicHodge.D.dR n l L P r M) :
    PadicHodge.D.dR n l L1 P r M := by
  have h' : PadicHodge.deRhamWithHodgeTateWeights n l L P r M := h
  show PadicHodge.deRhamWithHodgeTateWeights n l L1 P r M
  unfold PadicHodge.deRhamWithHodgeTateWeights PadicHodge.Loc PadicHodge.localGaloisComap at h' ⊢
  rw [e]
  exact ⟨⟨fd, h'.1.2⟩, h'.2⟩

lemma divisionPlaces_of_extension {l : ℕ} {L L1 : Fld} {D : Set (Ideal Zb)} (hL : Fd L) (hL1 : Fd L1) (le : L ≤ L1) (d : IsSplitPlaceSetAwayFromEll l L D) :
    IsSplitPlaceSetAwayFromEll l L1 D :=
  ⟨d.max, fun P h => BrauerDescentCMFields.spl_mono hL hL1 le (d.spl P h), d.ne, d.fin,
    fun P hP g hg => d.inv P hP g (Gal_anti (BrauerDescentCMFields.maximalRealSubfield_mono₂ le) hg)⟩

lemma frob_pow_act {K : Fld} {P : Ideal Zb} {φ : G} (h : IsFrob K P φ) (f : ℕ) (x : Zb) :
    φ ^ f • x - x ^ (GaloisComparison.qq K P ^ f) ∈ P := by
  induction f with
  | zero => simp
  | succ f ih =>
    have a : φ • (φ ^ f • x) - (φ ^ f • x) ^ GaloisComparison.qq K P ∈ P := h.2 _
    have b : (φ ^ f • x) ^ GaloisComparison.qq K P - (x ^ (GaloisComparison.qq K P ^ f)) ^ GaloisComparison.qq K P ∈ P :=
      Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ _) ih
    have c := P.add_mem a b
    rw [pow_succ', mul_smul, pow_succ (GaloisComparison.qq K P), pow_mul]
    simpa using c

lemma inv_mul_mem_inertia_of_smul_sub_pow_mem {P : Ideal Zb} {a b : G} {Q : ℕ} (hD : a ∈ Dec P) (ha : ∀ x : Zb, a • x - x ^ Q ∈ P)
    (hb : ∀ x : Zb, b • x - x ^ Q ∈ P) : a⁻¹ * b ∈ Ine P := by
  have hD' : a⁻¹ • P = P := (inv_mem hD : a⁻¹ ∈ MulAction.stabilizer G P)
  show ∀ x : Zb, (a⁻¹ * b) • x - x ∈ P
  intro x
  have z : b • x - a • x ∈ P := by simpa using P.sub_mem (hb x) (ha x)
  have w := Ideal.smul_mem_pointwise_smul a⁻¹ _ P z
  rw [hD'] at w
  simpa [mul_smul, smul_sub] using w

lemma hom_pow {Q : Type} [Group Q] {H : Subgroup G} {θ : G → Q} (h : IsHom H θ) {g : G} (hg : g ∈ H) (f : ℕ) :
    θ (g ^ f) = θ g ^ f := by
  induction f with
  | zero =>
    have := h 1 H.one_mem 1 H.one_mem
    rw [mul_one] at this
    simpa using this
  | succ f ih => rw [pow_succ, h _ (pow_mem hg f) _ hg, ih, pow_succ]

lemma chr_one {A : Type} [CommRing A] {θ : G → Aˣ} {g : G} (h : c1 θ g = 1) : θ g = 1 := by
  have := congrArg (fun M : GL (Fin 1) A => M.val 0 0) h
  exact Units.ext (by simpa [TensorProductLifting.dg] using this)

lemma chr_frob {l : ℕ} [Fact l.Prime] {L L1 : Fld} [NumberField L] [NumberField L1] {P : Ideal Zb}
    (le : L ≤ L1) (hP : P.IsMaximal) {φ φ₀ : G} (h : IsFrob L1 P φ) (h₀ : IsFrob L P φ₀) {f : ℕ}
    (hf : GaloisComparison.qq L1 P = GaloisComparison.qq L P ^ f) {θ : G → (Ol l)ˣ} (hr : IsRep (Gal L) (c1 θ))
    (hu : Unram L P (c1 θ)) : θ φ⁻¹ = θ φ₀⁻¹ ^ f := by
  have := hP
  have hh : IsHom (Gal L) θ := (TensorProductLifting.isRep_diagonalCharacters_iff.1 hr 0).1
  have m : φ ∈ Gal L := Gal_anti le h.1
  have i : φ⁻¹ * φ₀ ^ f ∈ Ine P := inv_mul_mem_inertia_of_smul_sub_pow_mem (Q := GaloisComparison.qq L1 P) (frob_Dec h) h.2
    (fun x => by rw [hf]; exact frob_pow_act h₀ f x)
  have m2 : φ⁻¹ * φ₀ ^ f ∈ Gal L := mul_mem (inv_mem m) (pow_mem h₀.1 f)
  have u : θ (φ⁻¹ * φ₀ ^ f) = 1 := chr_one (hu _ ⟨i, m2⟩)
  have e : φ⁻¹ = (φ⁻¹ * φ₀ ^ f) * φ₀⁻¹ ^ f := by simp
  rw [e, hh _ m2 _ (pow_mem (inv_mem h₀.1) f), u, one_mul,
    hom_pow hh (inv_mem h₀.1)]

end GaloisDataAscent
end DworkFamily
end
end
