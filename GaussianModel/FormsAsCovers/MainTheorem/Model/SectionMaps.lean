import GaussianModel.FormsAsCovers.MainTheorem.Model.Free.EvenSites

noncomputable section
namespace FormsAsCovers.Summit.Model.Over
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Tests.Filtration

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} (Y : X.Over) {H : (convex P).Convex}

def oddCopy : Y.Ring →+* Y.Ring := od.compLeft ℕ

variable {Y} {s t : Y.Ring} {a b c g : Deg H} {D : P → ℝ} {M : Y.Mod H}

theorem exists_oddCopy_eq (s : Y.Ring) : ∃ γ : 𝔖, Y.oddCopy s = γ • s := (exists_move_eq TestsBoundedBy.odd s).imp fun _ e =>
  funext fun n => (map_move TestsBoundedBy.odd (fun s : Y.Ring => s n) (fun _ _ => rfl) s).symm.trans (congrFun e n)

theorem oddCopy_mem (m : s ∈ Y.all.sec D) : Y.oddCopy s ∈ Y.all.sec D := let ⟨γ, e⟩ := exists_oddCopy_eq s; e ▸ Y.hasSwaps.copy γ m

theorem reach_copy (f : elen (M.obj a) ≠ ⊤) (m : s ∈ Y.all.sec ↑(b - a)) (γ : 𝔖) : reach M a b (γ • s) = reach M a b s := by
  have le {s} (m : s ∈ Y.all.sec ↑(b - a)) (γ : 𝔖) : reach M a b (γ • s) ≤ reach M a b s := by
    obtain ⟨θ, x, θ', y, -, e⟩ := Y.hasSwaps γ s
    replace x : θ ∈ Y.all.sec ↑(b - b) := by simpa using x
    exact e ▸ (reach_mul_le' f (by simpa using y) (Y.all.mul_mem_sub m x)).trans (reach_mul_le f m x)
  exact (le m γ).antisymm (by simpa using le (Y.hasSwaps.copy γ m) γ⁻¹)

variable (m : s ∈ Y.all.sec ↑(b - a))

end FormsAsCovers.Summit.Model.Over
