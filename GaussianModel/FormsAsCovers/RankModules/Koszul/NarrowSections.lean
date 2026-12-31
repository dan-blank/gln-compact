import GaussianModel.FormsAsCovers.RankModules.Koszul.SectionAction
import GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.TowerFiltration

noncomputable section
namespace FormsAsCovers.Labels.Koszul
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tests Finset
open Grand.Variety (Serves late emb)

variable {P A : Type} [Ring A] [MulSemiringAction Laurent.Sym A] {Y : Tests.Space P} {d : ℕ} (F : Filtration Y d A) {H : Y.Convex} (g : Y.under H)

def freshOff (Z : Set Site) (a : ℝ) : Set (F.Alg H) := F.of (a • g) '' {s | s ∈ F.sec ↑(a • g) ∧ Lies Zᶜ s}

def scalars (a : ℝ) : Set (F.Alg H) := F.of (a • g) '' {s | s ∈ F.sec ↑(a • g) ∧ s ∈ Subring.center A}

def HasSwaps : Prop := ∀ (γ : Laurent.Sym) (s : A), ∃ θ ∈ F.sec 0, ∃ θ' ∈ F.sec 0, θ * θ' = 1 ∧ θ * s * θ' = γ • s

instance {K : Type} [OpField K] (T : Tower K d P) : MulSemiringAction Laurent.Sym T.Ring where
  smul_one γ := funext fun _ => smul_one γ
  smul_mul _ _ _ := funext fun _ => smul_mul' ..

theorem hasSwaps_whole {K : Type} [OpField K] [Algebra ℚ K] (T : Tower K d P) : HasSwaps T.whole := fun γ s => by
  have this n : ∃ θ ∈ (T.X n).𝒜 0, ∃ θ' ∈ (T.X n).𝒜 0, θ * θ' = 1 ∧ θ * s n * θ' = γ • s n := by
    obtain ⟨_, ⟨θ, rfl⟩, -, e⟩ := Serves.out (K := UltraPower K late) γ ∅ (fun _ => s n) Set.countable_empty (by simp)
    have i : emb _ (T.X n).Lim θ.1 * emb _ _ θ⁻¹.1 = 1 := by rw [← map_mul, θ.mul_inv, map_one]
    exact ⟨_, (T.X n).const_mem θ, _, (T.X n).const_mem θ⁻¹.1, i, (congrArg (· * _) (e 0)).trans ((mul_assoc ..).trans ((congrArg _ i).trans (mul_one _)))⟩
  choose θ a θ' b i e using this
  exact ⟨θ, (Tower.mem_sec T.zero).2 (.of_mem a), θ', (Tower.mem_sec T.zero).2 (.of_mem b), funext i, funext e⟩

variable {F g}

theorem HasSwaps.fix (h : HasSwaps F) (γ : Laurent.Sym) (z : Subring.center A) : γ • z.1 = z := by
  obtain ⟨θ, -, θ', -, i, e⟩ := h γ z
  rw [← e, Subring.mem_center_iff.1 z.2, mul_assoc, i, mul_one]

theorem HasSwaps.copy (h : HasSwaps F) (γ : Laurent.Sym) {D s} (m : s ∈ F.sec D) : γ • s ∈ F.sec D := by
  obtain ⟨θ, a, θ', b, -, e⟩ := h γ s
  simpa [e] using F.mul (F.mul a m) b

end FormsAsCovers.Labels.Koszul
