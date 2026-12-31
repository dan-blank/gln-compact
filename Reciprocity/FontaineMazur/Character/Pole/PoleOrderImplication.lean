import Reciprocity.FontaineMazur.OrderOfPoleStatement

open Matrix

namespace FontaineMazurTheory

theorem exists_series_minimal {α : Type} [PartialOrder α] [OrderTop α] [WellFoundedLT α] [WellFoundedGT α]
    {stable : α → Prop} (top : stable ⊤) (a : α) :
    ∃ (n : ℕ) (W : ℕ → α), W 0 = a ∧ W n = ⊤ ∧ ∀ i < n, Minimal (fun U => W i < U ∧ stable U) (W (i + 1)) := by
  induction a using WellFoundedGT.induction with | _ a ih
  rcases eq_top_or_lt_top a with eq | lt
  · exact ⟨0, fun _ => a, rfl, eq, nofun⟩
  obtain ⟨b, hb⟩ := exists_minimal_of_wellFoundedLT (fun U => a < U ∧ stable U) ⟨⊤, lt, top⟩
  obtain ⟨n, W, rfl, last, step⟩ := ih b hb.1.1
  exact ⟨n + 1, fun | 0 => a | i + 1 => W i, rfl, last, fun | 0, _ => hb | i + 1, lt => step i (by omega)⟩

example {G : Type} [Group G] {ℓ r : ℕ} [Fact ℓ.Prime] (ρ : G →* GL (Fin r) (PadicAlgCl ℓ)) :
    ∃ (n : ℕ) (W : ℕ → Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ)), W 0 = ⊥ ∧ W n = ⊤ ∧
      ∀ i < n, Minimal (fun U => W i < U ∧ ∀ σ, ∀ v ∈ U, (ρ σ).val *ᵥ v ∈ U) (W (i + 1)) :=
  exists_series_minimal (by simp) ⊥

end FontaineMazurTheory
