import ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.MeasureHypotheses
import ArtinConjecture.SolubleLayers.Lagrangians.Identities
import ArtinConjecture.SolubleLayers.TwistPolynomials.FieldOfValues
import ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Defs
import ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
import ArtinConjecture.SolubleLayers.Algebra.Normality.LocalCompletion
import ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic
import ArtinConjecture.SolubleLayers.TwistPolynomials.Characters.LinePassage
import ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
noncomputable section
namespace ArtinSoluble.G
open R Char
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {C : Ctx D} {L L' : LimitField p} {ι σ : Type} {χ χ' η : C.UnitValuedFunctions}
  {w : ι → Place p} {c : ι → ι} {v : Place p} {F : Set (Place p)}

theorem Char.conj_c_iff (hL : IsFld D L) (x : 𝔾 p) : D.c * x * D.c⁻¹ ∈ L ↔ x ∈ L :=
  ⟨fun h => (conj_iff (hL.reached.N_le D.c_sq) x).1 (by simpa [mul_assoc] using hL.conj_mem _ h), hL.conj_mem x⟩

theorem Char.mark_φ_c (hL : IsFld D L) {v' g} (l : Line D v) (u : v.I ≤ L) (l' : Line D v') (u' : v'.I ≤ L) (hg : g ∈ L)
    (e : g • v' = D.c • v) : D.c * (C.mark L v).φ * D.c⁻¹ = g * (C.mark L v').φ * g⁻¹ := by
  have le := hL.reached.le_K
  rw [← (mark_φ_smul le l (l.smul D.conjugation_mem_conjugationFixedField) u D.conjugation_mem_conjugationFixedField (conj_c_iff hL)).2, ← e,
    (mark_φ_smul le l' (l'.smul (D.setting_le_conjugationFixedField (le hg))) u' (D.setting_le_conjugationFixedField (le hg)) (conj_iff hg)).2]

namespace Ctx

theorem Through.smul (h : C.Through L χ v) (hL : L ≤ D.K) (hχ : C.IsChar' L χ) {g} (hg : g ∈ L) : C.Through L χ (g • v) := by
  have l := h.line.smul (D.setting_le_conjugationFixedField (hL hg))
  obtain ⟨e1, e2⟩ := mark_φ_smul (C := C) hL h.line l h.unram (D.setting_le_conjugationFixedField (hL hg)) (conj_iff hg)
  refine ⟨l, I_smul_le (conj_iff hg) h.unram, fun x a b => ?_, ?_⟩
  · rw [← conj' hχ (inv_mem hg) b, inv_inv]
    exact h.unr _ (Place.mem_I_smul.1 a) (h.unram (Place.mem_I_smul.1 a))
  · rw [e1, e2, C.root_smul h.line g (hL hg), conj' hχ hg (mark_isDeep hL h.line h.unram).isFrob.1, h.eq]

theorem Anti.through (h : C.Anti L χ) (hχ : C.IsTwist L χ) (hL : IsFld D L) (l : Line D v) (u : v.I ≤ L) (i : Inert D L v) : C.Through L χ v := by
  refine ⟨l, u, hχ.unr v i, ?_⟩
  obtain ⟨g, hg, e⟩ := i
  have m := (mark_isDeep (C := C) hL.reached.le_K l u).isFrob.1
  rw [eq_one_of_sq D.p_ne_two (C.root_oneUnit l), eq_one_of_sq D.p_ne_two (hχ.1.oneUnit _ m), one_pow, one_mul]
  · rw [mul_eq_one_iff_eq_inv, ← h _ m, mark_φ_c hL l u l u hg e, conj' (.inl hχ.1) hg m]
  · rw [mul_eq_one_iff_eq_inv, ← C.root_c l, ← e, C.root_smul l g (hL.reached.le_K hg)]

theorem exists_dense [Finite σ] (hL : Reached D L) {χ : σ → C.UnitValuedFunctions} (h : ∀ s, C.IsChar' L (χ s) ∧ C.Nondeg L (χ s)) :
    ∃ 𝒜 : Set (𝔾 p), IsOpen 𝒜 ∧ ((L.toSubgroup ⊓ epsKer p : Subgroup _) : Set (𝔾 p)) ⊆ closure (𝒜 ∩ (L.toSubgroup ⊓ epsKer p : Subgroup _)) ∧
      ∀ g ∈ 𝒜, g ∈ L ∧ D.IsNontrivialInGamma g ∧ ∀ v : Place p, g ∈ v.D → ∀ s, C.Moves L (χ s) v :=
  (exists_thick hL.le_K hL.rot_surj h).imp fun _ e => ⟨e.1.1, e.1.dense, e.2⟩

end Ctx
end ArtinSoluble.G
