import Functoriality.SmallRank.LFunctions.Asai.QuadraticBaseChangeSigns
import Functoriality.SmallRank.NumberFields.BiquadraticExtensions.Existence
open NumberField IsDedekindDomain Filter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.A
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open ArtinSatoTate (sa saI pr)
namespace QuadraticCMBaseChange
variable {F : Fld} [NumberField F]
theorem bad_fin (M : DirichletMeanRules₂) (Pk : PlK) (P : TemperedTraceOrthogonality) (D : Dua) (H : Set (Hecke F)) (uh : ∀ η ∈ H, UH η)
    (sn : ∀ η ∈ H, ∀ᶠ v in cofinite, cx η v = 1 ∨ cx η v = -1) (t₁ t₂ : AutomorphicTensorProduct.Pl F → ℂ) (C : ℝ)
    (hb : ∀ᶠ v in cofinite, ‖t₂ v‖ ≤ C) (h1 : HasPlaceMean (fun v => t₂ v * conj (t₂ v)) 1) :
    {η | η ∈ H ∧ ∀ᶠ v in cofinite, cx η v * t₁ v = t₂ v}.Finite := by
  by_contra hf
  obtain ⟨T, hT, hc⟩ := (Set.not_finite.1 hf |> fun (x : Set.Infinite _) => x).exists_subset_card_eq (⌈C ^ 2⌉₊ + 1)
  have := card_le (fun v : AutomorphicTensorProduct.Pl F => (SymplecticTransfer.qv v : ℝ)) (Pk F).1 M T (fun η v => cx η v) t₁ t₂ C
    (fun i m => sn i (hT m).1) (fun i m j m' => orth P D M Pk (uh i (hT m).1) (uh j (hT m').1)) hb
    (fun i m => (hT m).2) h1
  rw [hc] at this
  push_cast at this
  linarith [Nat.le_ceil (C ^ 2)]
theorem per (hb : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (P : TemperedTraceOrthogonality) (D : Dua) (M : DirichletMeanRules₂) (Pk : PlK) (hF : TotallyRealFunctoriality.IsTotallyRealOrCM₂ F) {ρ R Dd : UC F} {χ : Hecke F}
    (h : Tm {ρ}) (hR : Tm {R}) (hD : Tm {Dd}) (eR : ∀ᶠ v in cofinite, sa R v = (sa ρ v).map (cx χ v * ·))
    (eD : ∀ᶠ v in cofinite, sa Dd v = (sa ρ v).map (·⁻¹)) (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) (u : UH Q.χ₁)
    (n1 : ¬ ∀ᶠ v in cofinite, cx Q.χ₁ v * tr {ρ} v = tr {ρ} v)
    (n2 : ¬ ∀ᶠ v in cofinite, cx Q.χ₁ v * tr {R} v = tr {Dd} v) :
    ∃ ρ' : UC Q.E, (∀ᶠ w in cofinite, sa ρ' w = (sa ρ (und Q.C₁.le w)).map (· ^ fd Q.C₁.le w)) ∧
      (IsTwistedSelfDual ρ' (fun w => cx χ (und Q.C₁.le w) ^ fd Q.C₁.le w) ↔ IsTwistedSelfDual ρ (cx χ)) := by
  obtain ⟨m1, m2, -, -, -, -, -, -⟩ := M _ _ (Pk F).1
  obtain ⟨Y, tY, eY⟩ := tw D h u
  obtain ⟨X, tX, eX⟩ := tw D hR u
  have ne1 : Y ≠ ρ := fun c => n1 (by
    subst c
    filter_upwards [eY] with v a
    rw [tr_one, ← sum_tw, ← a])
  have ne2 : X ≠ Dd := fun c => n2 (by
    subst c
    filter_upwards [eX] with v a
    rw [tr_one, tr_one, ← sum_tw, ← a])
  have i1 := ip2 P h h
  rw [if_pos rfl] at i1
  have i2 := ip2 P tY h
  rw [if_neg ne1] at i2
  have i2' : HasPlaceMean (fun v => cx Q.χ₁ v * tr {ρ} v * conj (tr {ρ} v)) 0 := by
    refine m1 _ _ _ ?_ i2
    filter_upwards [eY] with v a
    rw [tr_one Y, a, sum_tw, tr_one]
  have bt : ∀ᶠ v in cofinite, ‖tr {ρ} v * conj (tr {ρ} v)‖ ≤ (ρ.1.1 : ℝ) * ρ.1.1 := by
    filter_upwards [tr_bd Pk h] with v a
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul a a (norm_nonneg _) (Nat.cast_nonneg _)
  have b2 : Bdd fun v => cx Q.χ₁ v * tr {ρ} v * conj (tr {ρ} v) := ⟨(ρ.1.1 : ℝ) * ρ.1.1, by
    filter_upwards [bt] with v a
    rw [mul_assoc, norm_mul, norm_heckeUniformizerValue u, one_mul]
    exact a⟩
  have h1 : HasPlaceMean (fun v => tr {ρ} v * conj (tr {ρ} v) * (1 + cx Q.χ₁ v)) 1 := by
    have := m2 _ _ _ _ ⟨_, bt⟩ b2 i1 i2'
    rw [add_zero] at this
    exact m1 _ _ _ (Eventually.of_forall fun v => by ring) this
  obtain ⟨ρ', e'⟩ := bc1 hb P M Pk hF Q.C₁ h h1
  exact ⟨ρ', e', sd_iff P M Pk Q.C₁ h hR hD tX eR eD eX ne2 h1 e'⟩
end QuadraticCMBaseChange
end CyclicBaseChange.A
