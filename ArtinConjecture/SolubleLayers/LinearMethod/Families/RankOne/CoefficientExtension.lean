import ArtinConjecture.SolubleLayers.LinearMethod.Characters.HalvesDefs
import ArtinConjecture.SolubleLayers.LinearMethod.Characters.Statement
import ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.LimitForms
import ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.Defs
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.SpreadingIdentities
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.Coefficients
import ArtinConjecture.SolubleLayers.LinearMethod.Families.RankOne.LinearFormExtension
import ArtinConjecture.SolubleLayers.LinearMethod.Families.RankOne.HalvesCoefficientChange
namespace ArtinSoluble.L.Fam
open Filter
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {K : LimitField p} [B.Over K.toSubgroup] {S : Set (Place p)}
  [Fact (IsLevel K.toSubgroup S)] {𝒞 𝒞' : Coef p} {ν : Ch K} {π : ℕ → Z.Form}

variable (𝒞) in
theorem Coef.exists_big (E : PField p) [FiniteDimensional ℚ_[p] E] : ∃ 𝒞', 𝒞 ≤ 𝒞' ∧ CharacterCase.Big E 𝒞'.WW := by
  obtain ⟨ϖ, e, le, H⟩ := C.Crit.exists_basis E
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) ϖ)
  refine ⟨𝒞 ⊔ ⟨.adjoin ℚ_[p] {ϖ}⟩, le_sup_left, fun c => ?_⟩
  obtain ⟨z, l⟩ := Ultra.exists_hasLim (a := fun m => (c m).1) (.of_forall fun m => (c m).2.2)
  refine ⟨⟨z, (mem_ultralimitRing _).2 ⟨_, fun m => Br_le_Br_of_le le_sup_right ?_, l⟩⟩, l⟩
  obtain ⟨w, e⟩ := H (c m)
  exact e ▸ sum_mem fun i _ => mul_mem (Wr_le_unramifiedCompositumRing (w i).2) (pow_mem (Oc_le_Br ⟨ϖ, ⟨IntermediateField.mem_adjoin_simple_self _ _, le⟩, rfl⟩) _)

theorem Coef.mem_Wi_of_mem_Br {x} (h : x ∈ 𝒞.Br) : x ∈ C.Rec.CompletedUnramifiedIntegers p 𝒞.E := by
  refine ⟨closure_mono (Subring.closure_mono ?_) (𝒞.Br_eq_br_Oc.le h), 𝒞.exists_dv_Br.choose_spec.le _ h⟩
  rintro z (m | ⟨m, cop, e⟩)
  · obtain ⟨a, -, rfl⟩ := (𝒞.mem_integersInComplexPadic z).1 m
    exact .inl ⟨(IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]).comp 𝒞.E.val, a, rfl⟩
  · exact .inr ⟨m.totient, Nat.totient_pos.2 (Nat.pos_of_ne_zero fun e => (Fact.out : p.Prime).ne_one (by simpa [e] using cop)),
      (pow_eq_pow_of_modEq (Nat.ModEq.pow_totient cop.symm) e).trans (pow_one _)⟩

variable (B 𝒞) in
theorem Coef.exists_mix : ∃ (_ : Algebra ℤ_[p] 𝒞.WW) (_ : C.Mix.Coef p 𝒞.WW) (Z : Z.Coeffs B.toZ), C.Mix.Inside 𝒞.WW Z := by
  obtain ⟨Y⟩ := Z.nonempty_coeffs B.toZ
  let _ := ((Z.ofZp p).codRestrict 𝒞.WW fun a => 𝒞.mem_ultralimitRing.2 ⟨fun _ => algebraMap ℚ_[p] ℂ_[p] a, fun _ =>
    Oc_le_Br ((𝒞.mem_integersInComplexPadic _).2 ⟨algebraMap ℚ_[p] _ a, (norm_algebraMap' (PadicAlgCl p) (a : ℚ_[p])).trans_le a.2, rfl⟩), .const _⟩).toAlgebra
  exact ⟨‹_›, ⟨inferInstance, fun a => 𝒞.exists_dv_WW.choose_spec.le _ a.2,
    fun a n => not_le.1 fun h => n (isUnit_of_dvd_one (𝒞.ultralimitRing_dvd_iff.2 (norm_one.trans_le h))), fun _ => rfl⟩, Y,
    C.Crit.inside 𝒞.E Y fun b => (𝒞.mem_ultralimitRing.1 b.2).elim fun a h => ⟨fun m => ⟨_, mem_Wi_of_mem_Br (h.1 m)⟩, h.2⟩⟩

end ArtinSoluble.L.Fam
