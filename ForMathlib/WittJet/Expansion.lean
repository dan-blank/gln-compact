import ForMathlib.WittJet.Ball
import ForMathlib.Compatibility.MemLp
import ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial WittVector Matrix Valuation

attribute [local instance] gradedMonoid_weightLE

noncomputable section

namespace WittJet

variable {p : ℕ} [Fact p.Prime] {K S T ι κ μ : Type} [Field K] [CommRing S] [CommRing T] [Fintype κ]
  {n : ℕ} (x : ι → WittVector p S) (ν : Matrix ι κ (WittVector p S))

section Algebra

variable {R : Type} [CommRing R] [Algebra R S] {Q : JetRing R fun _ : ι ↦ n}

variable [Algebra R T] [Algebra S T] [IsScalarTower R S T]

local notation "φ" => WittVector.map (algebraMap S T)

variable {x ν}

end Algebra

variable {x ν} [Algebra K S] {v : Valuation S NNReal} [v.IsTrivialOn K] {e : ι → ℝ} {w' : κ → ℝ}
  {c : ℝ} {F : JetRing S fun _ : ι ↦ n}

end WittJet
