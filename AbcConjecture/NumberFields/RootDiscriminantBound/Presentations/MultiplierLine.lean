import AbcConjecture.NumberFields.RootDiscriminantBound.PresentationStatements.RandomMultiplier
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.CommonDenominatorIdeals
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.NearClassCount

noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcNumberFields.DegreeFree.CommonDenominatorParts (dualIdeal)
open NumberField Module

variable {F : Type} [Field F] [NumberField F]

private theorem inDual_zero : InDual (id : 𝓞 F → 𝓞 F) (0 : F) :=
  fun _ => ⟨0, by simp⟩

private theorem inDual_mul_integer {x : F} (hx : InDual (id : 𝓞 F → 𝓞 F) x) (c : 𝓞 F) :
    InDual (id : 𝓞 F → 𝓞 F) ((c : F) * x) := by
  intro i
  obtain ⟨m, hm⟩ := hx (c * i)
  refine ⟨m, ?_⟩
  rw [← hm]
  simp only [id]
  push_cast
  congr 1
  ring

theorem multiplierLineOf : MultiplierLineOf := by
  intro hlow F _ _ g R ε hR hε hRε
  by_cases hex : ∃ s₀ : 𝓞 F, s₀ ≠ 0 ∧ house (s₀ : F) ≤ R ∧
      ∃ η₀, InDual (id : 𝓞 F → 𝓞 F) η₀ ∧ house ((s₀ : F) * g - η₀) ≤ ε
  · obtain ⟨s₀, hs₀, hs₀R, η₀, hη₀, hη₀ε⟩ := hex
    have hs₀F : (s₀ : F) ≠ 0 := by exact_mod_cast hs₀
    refine ⟨η₀ / s₀, dualIdeal (η₀ / (s₀ : F)), ?_, fun s => Iff.rfl, ?_⟩
    · intro hbot
      have hmem : s₀ ∈ dualIdeal (η₀ / (s₀ : F)) := by
        change InDual (id : 𝓞 F → 𝓞 F) ((s₀ : F) * (η₀ / s₀))
        rwa [mul_div_cancel₀ _ hs₀F]
      rw [hbot, Ideal.mem_bot] at hmem
      exact hs₀ hmem
    · rintro s hsR ⟨η, hη, hηε⟩
      have hkey : (s : F) * η₀ = (s₀ : F) * η := by
        by_contra hne
        have hd : InDual (id : 𝓞 F → 𝓞 F) ((s : F) * η₀ - (s₀ : F) * η) :=
          AbcNumberFields.DegreeFree.CommonDenominatorParts.inDual_sub (inDual_mul_integer hη₀ s) (inDual_mul_integer hη s₀)
        have hrw : (s : F) * η₀ - (s₀ : F) * η =
            (s₀ : F) * ((s : F) * g - η) - (s : F) * ((s₀ : F) * g - η₀) := by ring
        have hsmall : house ((s : F) * η₀ - (s₀ : F) * η) ≤ 2 * R * ε := by
          rw [hrw]
          calc _ ≤ house ((s₀ : F) * ((s : F) * g - η)) +
                house ((s : F) * ((s₀ : F) * g - η₀)) := AbcNumberFields.DegreeFree.house_sub_le _ _
            _ ≤ house (s₀ : F) * house ((s : F) * g - η) +
                house (s : F) * house ((s₀ : F) * g - η₀) :=
                add_le_add (house_mul_le _ _) (house_mul_le _ _)
            _ ≤ R * ε + R * ε :=
                add_le_add (mul_le_mul hs₀R hηε (house_nonneg _) hR)
                  (mul_le_mul hsR hη₀ε (house_nonneg _) hR)
            _ = 2 * R * ε := by ring
        have norms_le_uniformBound := hlow F _ hd (sub_ne_zero.mpr hne)
        nlinarith [mul_nonneg hR hε]
      have hsy : (s : F) * (η₀ / s₀) = η := by
        rw [mul_div_assoc', hkey, mul_div_cancel_left₀ _ hs₀F]
      refine ⟨?_, ?_⟩
      · change InDual (id : 𝓞 F → 𝓞 F) ((s : F) * (η₀ / s₀))
        rw [hsy]
        exact hη
      · rw [mul_sub, hsy]
        exact hηε
  · refine ⟨0, ⊤, top_ne_bot, fun s => ?_, ?_⟩
    · simp only [Submodule.mem_top, mul_zero, true_iff]
      exact inDual_zero
    · rintro s hsR ⟨η, hη, hηε⟩
      have hs : s = 0 := by
        by_contra hs
        exact hex ⟨s, hs, hsR, η, hη, hηε⟩
      subst hs
      refine ⟨Submodule.mem_top, ?_⟩
      simp [house, hε]

end AbcNumberFields.DegreeFree
