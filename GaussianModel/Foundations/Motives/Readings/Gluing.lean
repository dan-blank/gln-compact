import GaussianModel.Foundations.Motives.Readings.SampleSpaces
import GaussianModel.Foundations.Motives.Readings.RegisterFlags
import GaussianModel.Foundations.Motives.Limits.Main

noncomputable section
namespace GaussianFoundations.Motives
open Set Filter Topology GaussianFoundations.Flag
variable {L : Lin} [World L] {ℓ : ℕ} {I : Type} {𝒰 : Ultrafilter ℕ}

namespace SubspaceLimitRule
open Lin.Map
variable {Λ : SubspaceLimitRule 𝒰 L L} {f g : ℕ → L.Map Unit Unit} {f' g' : L.Map Unit Unit}

theorem to_comp (k : Λ.To (fun n => (g n).graph) g'.graph) (h : Λ.To (fun n => (f n).graph) f'.graph) : Λ.To (fun n => (g n * f n).graph) (g' * f').graph := by
  change Λ.To (fun n => ((g n).comp (f n)).graph) (g'.comp f').graph
  simp only [graph_comp]; exact ((h.comap _).inf ((k.comap _).comap _)).map _

theorem eventually_aut (τ : ℕ → Aut L) : ∀ᶠ Λ in limiterFilter 𝒰 L, ∃ σ : Aut L, Λ.To (fun n => Aut.graph (τ n)) (Aut.graph σ) := by
  have one (τ : ℕ → Aut L) : ∀ᶠ Λ in limiterFilter 𝒰 L, ∃ g : L.Map Unit Unit, Λ.To (fun n => Aut.graph (τ n)) g.graph :=
    (eventually_to (.of_ht_le (.of_forall fun n => neutral_iff_le.1 (τ n).2.1))).mono fun Λ h =>
      ⟨ofGraph _ ((h.map _).unique (by simpa using Λ.to_top)) ((h.comap _).unique (by simpa using Λ.to_bot)), by rwa [graph_ofGraph]⟩
  filter_upwards [one τ, one fun n => (τ n)⁻¹, eventually_const 𝒰 (1 : L.Map Unit Unit).graph] with Λ ⟨f, h⟩ ⟨g, k⟩ o
  exact ⟨⟨⟨f, g, graph_injective ((to_comp h k).unique (by simpa using o)), graph_injective ((to_comp k h).unique (by simpa using o))⟩,
    h.neutral (.of_forall fun n => (τ n).2.1), k.neutral (.of_forall fun n => (τ n).2.2)⟩, h⟩

end SubspaceLimitRule

namespace GaussianModel
variable (G : GaussianModel L ℓ I) {A T : Finset I}

def chart (T : Finset I) (γ : Gate I (Fin ℓ)) (c : I →₀ ℝ) : L.SubspaceFlag := G.gate T γ • G.q T c

def Fits (T : Finset I) (γ : Gate I (Fin ℓ)) (c : I →₀ ℝ) : Prop := GateOn T γ.1 ∧ c.support ⊆ T

structure Glued where
  T : ℕ → Finset I
  top : Tendsto T atTop atTop
  fits (γ : Gate I (Fin ℓ)) (c) : ∀ᶠ n in atTop, Fits (T n) γ c
  Φ : ℕ → Aut L
  on (n) : Φ n ∈ Aut.on (range G.site)
  Y : Gate I (Fin ℓ) → (I →₀ ℝ) → L.SubspaceFlag
  eq {n γ c} : Fits (T n) γ c → Y γ c = Φ n • G.chart (T n) γ c

variable [Countable I]

instance [Fact (1 < ℓ)] : Countable (Gate I (Fin ℓ)) := by
  classical
  exact Function.Surjective.countable (f := fun a : Σ T : Finset I, Equiv.Perm (T → Fin ℓ) => Gate.ofPerm a.1 a.2)
    fun γ => let ⟨T, g⟩ := Gate.exists_finset γ; let ⟨σ, e⟩ := g.exists_perm; ⟨⟨T, σ⟩, e⟩

omit [Countable I] in
theorem Fits.inter {γ : Gate I (Fin ℓ)} {c S} (f : Fits T γ c) (g : GateOn S γ.1) (s : ↑c.support ⊆ S) (l : ∀ i ∈ T, i ∈ S → i ∈ A) : Fits A γ c :=
  ⟨.mono (S := ↑T ∩ S) ⟨fun x i m => (not_and_or.1 m).elim (f.1.writes x i) (g.writes x i), fun e i m =>
    dependsOn_inter (k := (γ.1 · i)) (S := T) (T := S) (fun _ _ e => f.1.reads e m.1) (fun _ _ e => g.reads e m.2) e⟩ fun i m => l i m.1 m.2, fun i m => l i (f.2 m) (s m)⟩

end GaussianModel

end GaussianFoundations.Motives
