import ArtinConjecture.SolubleLayers.LinearMethod.Characters.Boundary
import ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.LimitForms
import ArtinConjecture.SolubleLayers.LinearMethod.Characters.CriticalPoints
import ArtinConjecture.SolubleLayers.LinearMethod.Families.Scalars.Sharpness
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.AlgebraicSequences
import ArtinConjecture.SolubleLayers.LinearMethod.Families.RankOne.CoefficientExtension
import ArtinConjecture.SolubleLayers.LinearMethod.Families.Scalars.Sharpness
import ArtinConjecture.SolubleLayers.LinearMethod.Characters.CriticalPoints
import ArtinConjecture.SolubleLayers.LinearMethod.Characters.TypesAndFrames
noncomputable section
namespace ArtinSoluble.L.Fam
open Filter
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {K : LimitField p} [B.Over K.toSubgroup] {S : Set (Place p)}
  [Fact (IsLevel K.toSubgroup S)] {𝒞 𝒞' : Coef p} {ν : Ch K} {π : ℕ → Z.Form}

local instance FamilyRankOne.cnl : CA.IsCNL 𝒞.WW := {}

namespace FamilyRankOne
open CharacterCase
variable {a : B.PrimesAboveP K → ℕ} {s : ∀ v, Bool → Fin (a v) → PadicAbsoluteGaloisGroup₂ p} (hs : ∀ v : B.PrimesAboveP K, IsList v.K (s v)) [DecidableEq (B.PrimesAboveP K)]

abbrev places : Places B K where
  V := B.PrimesAboveP K
  g v := v.emb
  mem v := v.emb_mem
  reps := B.isReps K
  F v := v.K
  fld v s := SetLike.ext_iff.1 (B.fixingSubgroup_fld K v.emb) s
  a := a
  s := s
  list := hs

theorem exists_hom {E : PField p} [FiniteDimensional ℚ_[p] E] (h : Big E 𝒞.WW) :
    ∃ w : C.Rec.CompletedUnramifiedIntegers p E →+* 𝒞.WW, IsLocalHom w ∧ 𝒞.WW.subtype.comp w = (algebraMap ℂ_[p] _).comp (Subring.subtype _) := by
  refine ⟨((algebraMap ℂ_[p] _).comp (Subring.subtype _)).codRestrict 𝒞.WW fun x => ?_, ⟨fun x u => C.Rec.IwasawaFamilies.isUnit_iff.2 ?_⟩, rfl⟩
  · obtain ⟨b, l⟩ := h fun _ => x
    exact Set.mem_of_eq_of_mem ((Ultra.HasLim.const _).unique l) b.2
  · simpa using 𝒞.ultralimitRing_dvd_iff.1 (u.dvd (a := 1))

theorem univ_eq (W : Type) [CommRing W] [Algebra ℤ_[p] W] {ω : K.toSubgroup →ₜ* ℤ_[p]ˣ} {e : K.toSubgroup →* ℤˣ} (h : ∀ g, (ω g : ℤ_[p]) = (e g : ℤ)) :
    CharacterCase.univ W S ω = .ofChar ((Units.map (Int.castRingHom _).toMonoidHom).comp e * C.universalChar W K.toSubgroup S) :=
  MonoidHom.ext fun g => Matrix.ext fun _ _ => by simp [CharacterCase.univ, h]

variable [Algebra ℤ_[p] 𝒞.WW] [C.Mix.Coef p 𝒞.WW]

end FamilyRankOne

end ArtinSoluble.L.Fam
