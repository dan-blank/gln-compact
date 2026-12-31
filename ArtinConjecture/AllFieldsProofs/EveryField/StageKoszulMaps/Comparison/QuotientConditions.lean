import ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Comparison.FineSet
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageKoszulMapReduction
open CategoryTheory _root_.ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFields.Zeta
variable {p n M q r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] [NeZero q]

omit [Fact p.Prime] [NeZero q] in
theorem isSt_quot {R : Type} [CommRing R] [st : IsSt p R] {𝔟 : Ideal R} (h : 𝔟 ≠ ⊤) : IsSt p (R ⧸ 𝔟) where
  isLocal := by
    have := Ideal.Quotient.nontrivial_iff.2 h
    have := st.isLocal
    exact IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  artinian := by have := st.artinian; infer_instance
  nil := by simpa using st.nil.map (Ideal.Quotient.mk 𝔟)

theorem admissible_trivial_character {R W : Type} [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] {X : Side p K} {S : Set (Pl K)}
    (π : Submodule R (GA K n → W)) (pos : n ≠ 0) (lev : IsLev p S) (nil : IsNilpotent (p : R)) :
    (⟨W, π, ∅, ∅⟩ : Hyp n R X S).Ok 1 :=
  ⟨⟨lev, nil, fun _ => IsLocallyConstant.const 1⟩, pos, ⟨by simp, by simp⟩, .inr rfl⟩

theorem exists_quotient_kernels {R : Type} [CommRing R] [Algebra ℤ_[p] R] [st : IsSt p R] {X : Side p K} (κ : X.KroneckerData R) (𝔟 : Ideal R) :
    ∃ κ' : X.KroneckerData (R ⧸ 𝔟), IsKroneckerKernelImage (Ideal.Quotient.mk 𝔟) κ κ' :=
  FrameConstruction.exists_isKroneckerKernelImage κ st.nil _

variable (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B)

end ArtinAllFieldsProofs.StageKoszulMapReduction
