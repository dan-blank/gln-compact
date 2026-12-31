import GaussianModel.RankTwo.Multipliers.Jets.LineBundleJets
import GaussianModel.RankTwo.Multipliers.Jets.JetComparison
import GaussianModel.RankTwo.Multipliers.SharedClass.FarJetClass
import GaussianModel.RankTwo.Multipliers.Tails.Main
import GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Jets.Comparison
import GaussianModel.SteinbergRankThree.Descent.Tower.Construction.JetTails.Main

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Filter Topology Roofs

namespace Origin₃
variable {K : Ground} (O : Origin₃ K) (B : Ball) (u : ℕ → ℕ)

def lineBundleFatPointFilter : Filter (MovingFatPoint O B u) where
  sets := {P | ∃ s : Set _, s.Countable ∧ (∀ X ∈ s, (K.scaled u).Line X) ∧ ∀ T : MovingFatPoint O B u, (∀ X ∈ s, T.Line X) → T ∈ P}
  univ_sets := ⟨∅, by simp⟩
  sets_of_superset := fun ⟨s, c, l, h⟩ sub => ⟨s, c, l, fun T t => sub (h T t)⟩
  inter_sets := fun ⟨s, c, l, h⟩ ⟨s', c', l', h'⟩ => ⟨s ∪ s', c.union c', fun X m => m.elim (l X) (l' X), fun T t => ⟨h T (t · <| .inl ·), h' T (t · <| .inr ·)⟩⟩

structure Stage (A : ℕ) (η : ℝ) (k : ℕ) (θ : ℝ) : Prop where
  small : O.Small B
  deg (i) : 1 + (K.S.cls (O.prod B.members)).1 i ≤ k
  large : 1 ≤ A ∧ 6 * trimConst ^ 2 ≤ k ∧ 4 ≤ η * k
  pos : 0 < θ
  thin : θ * (2 * (k + k * k ^ 22) + θ) < ((1 / k ^ 2) ^ 2 / trimConst) ^ 2 / 3 * O.weight B
  short : ∃ M : ℕ, A ≤ M ∧ M ≤ k ∧ A ^ 2 ≤ M * η ∧ ∃ C ≤ (k : ℝ), O.HasTails B (η / M) C

variable {O B u} {X R P : ℕ → Sys (Fun K.k)} {A k : ℕ} {η θ ε : ℝ}

theorem HasTails.eventually {C} {f : Fin 2 → _} {m : Fin 2 → ℕ} {x : ℕ} (h : O.HasTails B ε C) (box : ∀ i, (K.scaled u).Box (f i) (Pi.single i 1)) (p : 0 < x)
    (l : ∀ i, m i ≤ x) (i) : ∀ᶠ T in O.lineBundleFatPointFilter B u, (K.scaled u).upper (T.jets (f 0 ^ m 0 * f 1 ^ m 1)) i (m i + ε * x) ≤ C * √x :=
  have ⟨s, c, line, h⟩ := h u f 1 0 box .one (by simp)
  ⟨s, c, line, fun T t => by simpa using h T t m x i (mod_cast p) (mod_cast l)⟩

end Origin₃
end RankTwoForms
