import GaussianModel.RankTwo.Multipliers.Nagata.ConditionCount
import GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Balls.SmallBalls.Main
import GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Nagata.Defs
import GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Nagata.HammingIdeal

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Lin.Sub Nagata SubsystemClass

variable {K L : Ground} {O : Origin₃ K} {z : Centre K L} {B : Ball} {n : ℕ}

namespace Origin₃

namespace Copy
section
variable (b : O.Copy z B n) (N A : (Fun L.k).Sub Unit) (p : ℝ)

local notation "σ" => Fun.map z.emb

theorem fixed : K.S.Fixed (sys b.source b.kernel) := b.sys_eq ▸ (O.fixed_prod _).pow n

variable {N A p} (x : (sys N A).Over L.S.V.const L.S.V.field) (off : On b.sitesᶜ N ∧ On b.sitesᶜ A)
include off

include x

variable (p0 : 0 ≤ p)
include p0

end

variable {u v : ℕ → ℕ} (b : ∀ n, O.Copy z B (v n)) {N A : ℕ → (Fun L.k).Sub Unit} {p κ : ℕ → ℝ} (h : O.Small B) (top : Tendsto v 𝒩 atTop)
  (x : (fam L u).Over fun n => sys (N n) (A n)) (off : ∀ n, On (b n).sitesᶜ (N n) ∧ On (b n).sitesᶜ (A n)) (p0 : ∀ n, 0 ≤ p n)
include h top x off p0

end Copy
end Origin₃
end RankTwoForms
