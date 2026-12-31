import GaussianModel.RankTwo.Multipliers.Nagata.HammingIdeal
import GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Balls.SmallBalls.CommonDivisors

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Surf Nagata

variable {K L : Ground} {O : Origin₃ K} {B : Ball} {u k : ℕ → ℕ} {t : ℝ}

namespace Origin₃.Proper
variable (h : O.Proper B) (z : Centre K L)
include h

variable (top : Tendsto u 𝒩 atTop)
include top

theorem over_sub : (fam L k).Over fun n => (O.ham z B (u n)).sub := (h.converges_hamming z top).1.over

theorem hasTerms_sub : HasTerms ((fam L u).cls fun n => (O.ham z B (u n)).sub) fun _ => O.rest z B :=
  (HasTerms.cls (h.converges_hamming z top)).limit ((h.tendsto_cls z).comp top)

end Origin₃.Proper
end RankTwoForms
