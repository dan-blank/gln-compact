import Mathlib
import AnabelianGeometry.Foundations.Curves.ExactFormsSpecialization.GeneratorsAgree
import AnabelianGeometry.Foundations.Curves.ExactForms.Part03
import AnabelianGeometry.Foundations.Curves.ExactForms.ValueOfPower

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem exists_algebraicIndependent_fin₂ {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hU : IsUniversalDomain p K k Ω) (n : ℕ) :
    ∃ z : Fin n → Ω, AlgebraicIndependent (k0 K k Ω).toSubfield z := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k Ω
  have hinf : Infinite s := by
    have h1 := hU.2.2.2
    rw [← hs.cardinalMk_eq_trdeg] at h1
    exact Cardinal.infinite_iff.mpr h1
  let emb := Infinite.natEmbedding s
  let z : Fin n → Ω := fun i => (emb i : Ω)
  have hzk : AlgebraicIndependent k z :=
    hs.1.comp _ (emb.injective.comp Fin.val_injective)
  refine ⟨z, ?_⟩
  let φ : k ≃+* (k0 K k Ω).toSubfield :=
    RingEquiv.ofBijective ((IsScalarTower.toAlgHom K k Ω).toRingHom.rangeRestrictField)
      ⟨fun a b h => (IsScalarTower.toAlgHom K k Ω).toRingHom.injective (congrArg Subtype.val h),
        fun ⟨y, ⟨a, ha⟩⟩ => ⟨a, Subtype.ext ha⟩⟩
  rw [algebraicIndependent_iff_injective_aeval] at hzk ⊢
  have hcomp : ∀ q : MvPolynomial (Fin n) k,
      MvPolynomial.aeval z (MvPolynomial.map φ.toRingHom q) = MvPolynomial.aeval z q := by
    intro q
    simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    congr 1
  intro P P' hPP
  have e1 : ∀ P : MvPolynomial (Fin n) (k0 K k Ω).toSubfield,
      MvPolynomial.map φ.toRingHom (MvPolynomial.map φ.symm.toRingHom P) = P := by
    intro P
    rw [MvPolynomial.map_map]
    have : φ.toRingHom.comp φ.symm.toRingHom = RingHom.id _ := by ext a; simp
    rw [this, MvPolynomial.map_id]
  rw [← e1 P, ← e1 P', hcomp, hcomp] at hPP
  have := hzk hPP
  rw [← e1 P, ← e1 P', this]

end PadicSections.G
