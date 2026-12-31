import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.StandardData
import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.WeilPairing
import ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP
import Functoriality.SmallRank.NumberFields.SUnits.Hermite
import Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
noncomputable section
namespace ArtinSoluble.Z.Std
open NumberField
open FrobeniusInertiaGalois₂ (Fld Gal mem_Gal mem_of_fixed)
variable {p : ℕ} [hp : Fact p.Prime] {k : Fld} {G : Subgroup GQ} {Φ : Set GQ} {g s : GQ}

theorem embOf_eq : K.embOf k g = K.embOf k s ↔ g⁻¹ * s ∈ Gal k := by
  rw [mem_Gal, RingHom.ext_iff, Subtype.forall]
  exact forall₂_congr fun x _ => Qb.toC.injective.eq_iff.trans (eq_comm.trans g.symm_apply_eq.symm)

theorem embOf_surjective : Function.Surjective (K.embOf k) := fun φ => by
  obtain ⟨g, hg⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) Qb.toC (ComplexEmbedding.lift Qb φ) (Subsingleton.elim _ _)
  exact ⟨g.symm, by rw [K.embOf, ← RingHom.comp_assoc, hg, ComplexEmbedding.lift_comp_algebraMap]⟩

theorem conjugate_embOf : ComplexEmbedding.conjugate (K.embOf k g) = K.embOf k (Qb.conj * g) :=
  RingHom.ext fun _ => (Qb.toComplex_conj _).symm

theorem exists_above [NumberField k] (P : Ideal (𝓞 k)) (hP : P.IsPrime) (h : (p : 𝓞 k) ∈ P) :
    ∃ v : QPlace, v.char = p ∧ v.ideal.under (𝓞 k) = P := by
  let x := WeilDeligneTheory.ptV k ⟨P, hP, by rintro rfl; simp [hp.out.ne_zero] at h⟩
  have e : x.P.under (𝓞 k) = P := x.ov
  exact ⟨⟨x.P, x.max⟩, QPlace.char_eq_of_mem hp.out (by simpa using e.ge h), e⟩

variable (p G Φ) in
structure IsType : Prop where
  cm : ∀ g : GQ, Qb.conj⁻¹ * (g * Qb.conj * g⁻¹) ∈ G
  unr : ∀ v : QPlace, v.char = p → v.I ≤ G
  mul : ∀ g, ∀ s ∈ G, g * s ∈ Φ ↔ g ∈ Φ
  conj : ∀ g, Qb.conj * g ∈ Φ ↔ g ∉ Φ

namespace IsType
variable [NumberField k]

theorem mem_typeOf (h : IsType p (Gal k) Φ) : K.embOf k g ∈ K.typeOf k Φ ↔ g ∈ Φ := by
  simp only [K.typeOf, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs, e⟩ => by simpa using (h.mul s _ (embOf_eq.1 e)).2 hs, fun h => ⟨g, h, rfl⟩⟩

theorem isCMField (h : IsType p (Gal k) Φ) : IsCMField k := by
  have comm : ∀ (g : GQ) (x : k), Qb.conj (g x) = g (Qb.conj x) := fun g x =>
    g.symm_apply_eq.1 (Qb.conj.symm_apply_eq.1 (mem_Gal.1 (h.cm g⁻¹) x x.2))
  let σ : k →+* k := ((Qb.conj : Qb →+* Qb).comp (algebraMap k Qb)).codRestrict k fun x =>
    mem_of_fixed fun g hg => (comm g x).symm.trans (congrArg Qb.conj (mem_Gal.1 hg x x.2))
  refine AutomorphicTensorProduct.isCMField_of_isConj k (σ := .ofBijective σ.toRatAlgHom (AlgHom.bijective _)) (fun e => ?_)
    (embOf_surjective.forall.2 fun g => conjugate_embOf.trans (RingHom.ext fun x => congrArg Qb.toC (comm g x)))
  exact iff_not_self ((h.mul 1 Qb.conj (mem_Gal.2 fun x hx => congrArg Subtype.val (AlgEquiv.congr_fun e ⟨x, hx⟩))).symm.trans (h.conj 1))

def toCM (h : IsType p (Gal k) Φ) (odd : p ≠ 2) (j : ℂ ≃+* PadicAlgCl p) : K.CMTypeData k p where
  odd := odd
  isCM := h.isCMField
  unr := (not_dvd_discr_iff_forall_mem k (𝓞 k) (Nat.prime_iff_prime_int.1 hp.out)).2 fun P hP m => by
    obtain ⟨v, hv, rfl⟩ := exists_above (p := p) P hP (by simpa using m)
    exact WeilDeligneTheory.unram_int k v.ideal (h.unr v hv)
  j := j
  Φ := K.typeOf k Φ
  type := embOf_surjective.forall.2 fun g => by rw [conjugate_embOf, h.mem_typeOf, h.mem_typeOf, h.conj]
  b := 1

theorem periodOf_ne {G : OpenSubgroup GQ} (h : IsType p G Φ) (odd : p ≠ 2) {ι : ℂ →+* ℂ_[p]} (j : PadicAlgCl p ≃+* ℂ)
    (e : ∀ a, ι (j a) = a) (g) : periodOf ι G Φ g ≠ 0 := by
  rw [← show Gal (IntermediateField.fixedField G.toSubgroup) = G from InfiniteGalois.fixingSubgroup_fixedField ⟨G.toSubgroup, G.isClosed⟩] at h
  unfold periodOf; split_ifs with _ m <;> try exact one_ne_zero
  rw [show ι = (h.toCM odd j.symm).ι from RingHom.ext fun z => (congrArg ι (j.apply_symm_apply z)).symm.trans (e _)]
  exact (h.toCM odd j.symm).Ω_ne_zero ⟨_, m⟩

end IsType

theorem conj_mul (B : Base p) (g) : Qb.conj * g ∈ B.E ↔ g ∉ B.E :=
  (Subgroup.mul_mem_iff_of_index_two B.index).trans (iff_false_left B.imaginary)

theorem isType_base (B : Base p) : IsType p B.E (B.type false) where
  cm g := by simp only [Subgroup.mul_mem_iff_of_index_two B.index, inv_mem_iff]; tauto
  unr v h := v.I_le_D.trans (B.split v h)
  mul g s (hs : s ∈ B.E) := by simp [Base.type, mul_mem_cancel_right hs]
  conj g := by simp [Base.type, conj_mul]

end ArtinSoluble.Z.Std
