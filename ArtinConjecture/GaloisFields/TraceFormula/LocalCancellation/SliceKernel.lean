import ArtinConjecture.GaloisFields.TraceFormula.LocalCancellation.GlobalKernel
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceClassKernel
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8

def SlicePer {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (P : Finset (places k).V) (v : (places k).V) {r : ℕ}
    (c : Cf (base T) r) (Sg : ValuationSlice k → Finset (RamanujanSelberg.Pl k)) (ν : ValuationSlice k → Measure (ArtinGalois.Pair.Dat k))
    (d : ValuationSlice k → ArtinGalois.Pair.Dat k → ℂ) (Sg₀ : ValuationSlice k → Finset (RamanujanSelberg.Pl k))
    (ν₀ : ValuationSlice k → Measure (ArtinGalois.Pair.Dat k)) (ℓ : ValuationSlice k → ℤ → ArtinGalois.Pair.Dat k → ℂ) : Prop :=
  ∀ u : ValuationSlice k, (∀ w ∈ u.support, w ∈ P) → u v = 0 → ∀ G : (Fin c.1 → ℝ) → ℂ, Continuous G → HasCompactSupport G →
    (∀ j : ℤ, ∫ x, lift (Sg (u + Finsupp.single v j)) c.2.1 G x * d (u + Finsupp.single v j) x ∂ν (u + Finsupp.single v j) =
      ∫ x, lift (Sg₀ u) c.2.1 G x * ℓ u j x ∂ν₀ u) ∧
    (∀ j : ℤ, Integrable (fun x => lift (Sg₀ u) c.2.1 G x * ℓ u j x) (ν₀ u)) ∧
    Summable fun j : ℤ => ∫ x, ‖lift (Sg₀ u) c.2.1 G x * ℓ u j x‖ ∂ν₀ u

section pf
variable {k : Fld} [NumberField k] [IsCMField k]

def fibEquiv {P : Finset (places k).V} {v : (places k).V} (hv : v ∈ P) (u : ValuationSlice k) (hu : ∀ w ∈ u.support, w ∈ P)
    (hu0 : u v = 0) : ℤ ≃ {t : {t : ValuationSlice k // ∀ w ∈ t.support, w ∈ P} // t.1.erase v = u} where
  toFun j := ⟨⟨u + Finsupp.single v j, fun w hw => by
      rcases Finset.mem_union.mp (Finsupp.support_add hw) with h | h
      · exact hu w h
      · rw [Finsupp.support_single_subset h |> Finset.mem_singleton.mp]; exact hv⟩, by
    rw [Finsupp.erase_add, Finsupp.erase_single, add_zero,
      Finsupp.erase_of_notMem_support (Finsupp.notMem_support_iff.mpr hu0)]⟩
  invFun t := t.1.1 v
  left_inv j := by simp [hu0]
  right_inv t := by
    obtain ⟨⟨t, ht⟩, he⟩ := t
    apply Subtype.ext; apply Subtype.ext
    simp only
    ext w
    by_cases hw : w = v
    · subst hw; simp [hu0]
    · rw [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hw), add_zero, ← he, Finsupp.erase_ne hw]

theorem sliceSum_of_per {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {r : ℕ} {P : Finset (places k).V}
    {v : (places k).V} (hv : v ∈ P) {c : Cf (base T) r} {Sg : ValuationSlice k → Finset (RamanujanSelberg.Pl k)} {ν : ValuationSlice k → Measure (ArtinGalois.Pair.Dat k)}
    {d : ValuationSlice k → ArtinGalois.Pair.Dat k → ℂ} {Sg₀ : ValuationSlice k → Finset (RamanujanSelberg.Pl k)}
    {ν₀ : ValuationSlice k → Measure (ArtinGalois.Pair.Dat k)} {ℓ : ValuationSlice k → ℤ → ArtinGalois.Pair.Dat k → ℂ} (hper : SlicePer T P v c Sg ν d Sg₀ ν₀ ℓ)
    {κ₀ LD : ValuationSlice k → ArtinGalois.Pair.Dat k → ℂ} (hsum : ∀ u, ∀ᵐ x ∂ν₀ u, HasSum (fun j => ℓ u j x) (κ₀ u x * LD u x)) :
    SliceSum T P v c Sg ν d Sg₀ ν₀ (fun u x => κ₀ u x * LD u x) := by
  intro u hu hu0 G hG hGc
  obtain ⟨hid, hint, hsm⟩ := hper u hu hu0 G hG hGc
  have h1 := hasSum_integral_of_summable_integral_norm hint hsm
  have h2 : ∫ x, ∑' j, lift (Sg₀ u) c.2.1 G x * ℓ u j x ∂ν₀ u =
      ∫ x, lift (Sg₀ u) c.2.1 G x * (κ₀ u x * LD u x) ∂ν₀ u :=
    integral_congr_ae ((hsum u).mono fun x hx => by dsimp only; rw [tsum_mul_left, hx.tsum_eq])
  rw [h2] at h1
  have h3 : HasSum (fun j : ℤ => ∫ x, lift (Sg (u + Finsupp.single v j)) c.2.1 G x * d (u + Finsupp.single v j) x
      ∂ν (u + Finsupp.single v j)) (∫ x, lift (Sg₀ u) c.2.1 G x * (κ₀ u x * LD u x) ∂ν₀ u) := by
    simp only [hid]; exact h1
  exact ((fibEquiv hv u hu hu0).hasSum_iff).mp h3
end pf

end ArtinGaloisProofs.SliceClassKernel
