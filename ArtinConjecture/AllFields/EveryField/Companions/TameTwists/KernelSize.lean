import ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
import ArtinConjecture.AllFieldsProofs.EveryField.NormOneUnits.Units
noncomputable section
namespace ArtinAllFields.EF.Companions₂.TameTwists
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter MC
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K} {X S T : F.Lev}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p u.K → ℤ}

theorem exists_inf (np : ∃ σ τ, m σ ≠ m τ) (γ : Path 𝒯 t C m) : ∃ g, 𝒯.d g = 1 ∧ ¬ IsOfFinOrder (γ.χ g) := by
  obtain ⟨z, one, nm, inf⟩ := ArtinAllFieldsProofs.NormOneUnitCMType.exists_unit np
  refine ⟨𝒯.S.π z, ?_, fun h => inf ?_⟩
  · rw [𝒯.π_eq, onUnits_apply, 𝒯.d_π, show fixingCyclotomicCharacter (art u.K z) = 1 from Units.ext (Subtype.ext ((cyclotomicCharacter_artinMap z).trans (by simp [nm]))), map_one]
  · exact (Function.Injective.isOfFinOrder_iff (f := (algebraMap (PadicAlgCl p) C).toMonoidHom) (algebraMap (PadicAlgCl p) C).injective).1
      ((congrArg IsOfFinOrder (γ.centre z one)).mp ((Units.coeHom C).isOfFinOrder h))

theorem inf_order (np : ∃ σ τ, m σ ≠ m τ) {e : ℤ} (γ : Path 𝒯 t C (m · - e)) (U : Set 𝒯.G) (op : IsOpen U) (ne : (U ∩ {g | 𝒯.an.d g = 1}).Nonempty) :
    ((fun g => (γ.χ g : C) - 1) '' (U ∩ {g | 𝒯.an.d g = 1})).Infinite := by
  obtain ⟨g, d, inf⟩ := exists_inf (by simpa using np) γ
  obtain ⟨a, mem, (da : 𝒯.d a = 1)⟩ := ne
  have := (mapClusterPt_one_atTop_pow g).frequently (((continuous_const_mul a).tendsto' 1 a (mul_one a)).eventually_mem (op.mem_nhds mem))
  refine Set.infinite_of_injOn_mapsTo (f := fun n : ℕ => (γ.χ (a * g ^ n) : C) - 1) (fun i _ k _ h => injective_pow_iff_not_isOfFinOrder.2 inf (Units.ext (by simpa using h)))
    (fun n h => ⟨_, ⟨h, by simp [d, da]⟩, rfl⟩) (Nat.frequently_atTop_iff_infinite.1 this)

end ArtinAllFields.EF.Companions₂.TameTwists
