import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Steps
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Lemmas
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.PullbackAlongGroupMap

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis Cor)
open PadicSections.G (EquivariantMatrixRingMap.comp EquivariantMatrixRingMap.one EquivariantMatrixRingMap.spec)
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
theorem lq_ext {s t : ConstantPreservingAut₃ Ω F} (h : s.σ = t.σ) : s = t := by cases s; cases t; cases h; rfl
theorem lq_mul (T : PicardTorsionBasis l Ω F) {s s' t : ConstantPreservingAut₃ Ω F} (h : t.σ = s.σ * s'.σ) : ms T t = ms T s * ms T s' := by
  rw [ms, (((Pf.tm_holds₂ l Ω F T).2.2.2 s s' t).2 h).1, EquivariantMatrixRingMap.comp]
theorem lq_one (T : PicardTorsionBasis l Ω F) {s : ConstantPreservingAut₃ Ω F} (h : s.σ = 1) : ms T s = 1 := by
  rw [ms, (((Pf.tm_holds₂ l Ω F T).2.2.2 s s s).1 h).1, EquivariantMatrixRingMap.one]
theorem lq_chi [IsAlgClosed Ω] (j : Ω →+* ℂ_[l]) {g : Ω ≃+* Ω} {σ : Au l} (h : ∀ c, j (g c) = σ (j c)) : cyclotomicCharacter Ω l g = cyclotomicCharacter ℂ_[l] l σ := by
  have : CharZero Ω := j.charZero
  refine Units.ext (PadicInt.ext_of_toZModPow.1 fun n => ZMod.val_injective _ ?_)
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (l ^ n)
  have z' := z.map_of_injective j.injective
  refine z'.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ?_
  rw [← cyclotomicCharacter.spec l σ _ z'.pow_eq_one, ← map_pow, ← cyclotomicCharacter.spec l g _ z.pow_eq_one, h]
theorem lq_det (s6 : S6) (l2 : l ≠ 2) {b : ConstantFieldWithResidueMap l Ω κ} (ff : IsFunField Ω F) (T : PicardTorsionBasis l Ω F) {z s : ConstantPreservingAut₃ Ω F} {σ : Au l} (oz : AutLiesOver b z 1) (os : AutLiesOver b s σ) (zl : ms T z ^ l = 1) (c : Commute (ms T s) (ms T z))
    (g : End ℚ_[l] (ms T z - 1).range) (hg : ∀ v, (g v).1 = ms T s v) {n : ℕ} (r : finrank ℚ_[l] (ms T z - 1).range = 2 * n) : algebraMap _ ℂ_[l] g.det = chi σ ^ n := by
  have := b.ok.1.1
  have : CharZero Ω := b.j.charZero
  obtain ⟨J, -, j0, hJ⟩ := Pf.wp_holds₂ l Ω F T (.inl this) ff (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  have k : ∀ s σ, AutLiesOver b s σ → ∃ M, ms T s = Matrix.toLin' M ∧ (M.map (algebraMap _ _)).transpose * J * M.map (algebraMap _ _) = chi σ • J := fun s σ ⟨f, a, e⟩ =>
    ⟨_, rfl, (hJ s f a).trans (by rw [PadicSections.G.ArtinSchreierPicard.ch, lq_chi b.j e]; rfl)⟩
  obtain ⟨Z, e, a⟩ := k z 1 oz
  obtain ⟨M, e', a'⟩ := k s σ os
  have q : ms T z - 1 = (Z - 1).toLin' := by rw [e, map_sub, Matrix.toLin'_one]; rfl
  rw [e, e'] at c
  rw [e] at zl
  rw [e'] at hg
  generalize ms T z - 1 = Y at g hg r q
  subst q
  exact s6 l _ J Z M _ g n l2 j0 (Matrix.toLin'.injective (by rw [Matrix.toLin'_pow, Matrix.toLin'_one]; exact zl)) (a.trans (by simp [chi]))
    a' (Matrix.toLin'.injective (by rw [Matrix.toLin'_mul, Matrix.toLin'_mul]; exact c.eq)) hg r
end ProPGrothendieck.AbsoluteGenusZero.N
