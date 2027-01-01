import GaussianModel.FormsAsCovers.Sheaf.Growth.InductionStep
import GaussianModel.FormsAsCovers.Sheaf.SequenceRing.Columns
import GaussianModel.FormsAsCovers.Sheaf.SequenceRing.LimitModule

namespace FormsAsCovers.Sheaf.Growth

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology FormsAsCovers.Sheaf.Ring
open Grand.Toric (seg seg_nsmul)

variable {K E I : Type} [OpField K] [AddCommGroup E] {d r s : ℕ} {h Q : Val E → ℝ} {φ ψ : E} {t : ℝ}

def Edges (r : ℕ) (h : Val E → ℝ) : Prop := ∃ φ : Fin r → E, (∀ j, seg (φ j) ≤ h) ∧ 0 ≤ h ∧ h ≤ ∑ j, seg (φ j)

theorem edges_seg (φ : E) : Edges 1 (seg φ) := ⟨fun _ => φ, by simp [Toric.seg_nonneg]⟩

theorem Edges.add : Edges r h → Edges s Q → Edges (r + s) (h + Q)
  | ⟨φ, a, b, c⟩, ⟨ψ, a', b', c'⟩ => ⟨Fin.append φ ψ, Fin.addCases (fun j => by simpa using le_add_of_le_of_nonneg (a j) b')
    fun j => by simpa using le_add_of_nonneg_of_le b (a' j), add_nonneg b b', by simpa [Fin.sum_univ_add] using add_le_add c c'⟩

theorem exists_edges (p : IsPolytope h) (z : 0 ≤ h) : ∃ r, Edges r h := by
  obtain ⟨s, le, vertex⟩ := isPolytope_iff.1 p
  refine ⟨_, (s.equivFin.symm ·), fun j G => max_le (le _ (Subtype.prop _) G) (z G), z, fun G => ?_⟩
  obtain ⟨φ, m, e⟩ := vertex G
  exact le_trans (by simp [seg, ← e]) (Finset.single_le_sum (f := fun j => seg (s.equivFin.symm j).1) (fun _ _ => Toric.seg_nonneg _) (Finset.mem_univ (s.equivFin ⟨φ, m⟩)) G)

variable [Module ℚ E] (X : Variety K E d)

theorem vol_nsmul_seg (p : IsPolytope h) (φ : E) (n : ℕ) : X.vol (h + n • seg φ) = X.vol h + n * (X.vol (h + seg φ) - X.vol h) := by
  have shift (D) (φ : E) : X.vol (fun G => D G + G φ) = X.vol D := by rw [Pads.vol, ← X.map_Γ, gauge_map_eq _ (injective_act X (X.unit.val_isUnit φ))]; rfl
  induction n using Nat.twoStepInduction with
  | zero | one => simp
  | more n a b =>
    have := X.vol_affine (p.add ((Toric.isPolytope_seg φ).natCast_smul n)) φ
    rw [← shift (fun G => _ + max (-G φ) 0) φ, ← shift (fun G => _ + |G φ|) φ] at this
    have : X.vol (h + (n + 1) • seg φ) + X.vol (h + (n + 1) • seg φ) = X.vol (h + (n + 2) • seg φ) + X.vol (h + n • seg φ) := by
      convert this using 3 <;> simp [seg, add_mul, funext_iff] <;> grind
    push_cast at b ⊢; linarith

theorem vol_nsmul_seg_le (p : IsPolytope h) (φ : E) {n : ℕ} (z : 0 < n) : X.vol (h + n • seg φ) ≤ n * X.vol (h + seg φ) := by
  nlinarith [vol_nsmul_seg X p φ n, vol_nonneg X h, (Nat.one_le_cast (α := ℝ)).2 z]

def Legs (φ ψ : E) : Prop := ∃ c > 0, ∀ᶠ N : ℕ in atTop, c * N ^ 2 ≤ X.vol (X.H + N • (seg φ + seg ψ))

variable {X}

variable (l : Legs X φ ψ) {𝒰 : Ultrafilter I} {c N : I → ℕ+} (S : I → ℕ+) (fast : Tendsto (fun i => (c i ^ d / N i : ℝ)) 𝒰 (𝓝 0))

variable [Algebra ℚ K]

end FormsAsCovers.Sheaf.Growth
