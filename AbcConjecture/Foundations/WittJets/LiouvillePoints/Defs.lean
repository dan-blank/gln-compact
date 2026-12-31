module

public import AbcConjecture.Foundations.Heights.Transfer.LimitData
public import AbcConjecture.Foundations.Heights.RealPlace.IsometricEmbedding
public import AbcConjecture.Foundations.WittJets.LiouvillePoints.OrderClasses

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AbcFoundations.Heights
open HCone

namespace Setup
variable {R : Regime} (S : Setup R)

abbrev SubobjectSeq : Type := ℕ → S.A.M.Sub Unit

theorem exists_ultra : ∃ (N : Type) (_ : RkLat N), Nonempty (RkLat.IsUltra R.U (fun _ => S.A.M.Sub Unit) N) :=
  RkLat.exists_ultra R.U _ 1 fun _ => S.A.mass.le

def SubobjectUltraproduct : Type := S.exists_ultra.choose

instance : RkLat S.SubobjectUltraproduct := S.exists_ultra.choose_spec.choose

def centeredIndicator (T : S.SubobjectSeq) (i : ℕ) : S.A.M.F :=
  ((S.lam i : ℝ≥0) • Fil.ind (T i)).addConst (-(⌊(S.lam i : ℝ) * FiniteLengthSystem.lg (T i)⌋ : ℤ))

open Classical in
def cl (T : S.SubobjectSeq) : S.X := if h : ∃ x : S.X, S.Rep (S.centeredIndicator T) x.1 then h.choose else 0

def dg (T : S.SubobjectSeq) : ℝ := ulim R.U fun i => S.d.deg (T i) / (S.lam i * R.J i)

abbrev P₀ (R : Regime) : LimitPlaceIndex := .inf (u₀ R)

def bν (x z : S.X) : ℝ := S.data.auxiliaryFunction₃ (P₀ R) x (S.data.ν (P₀ R) z)

def Psi (z : S.X) (T : S.SubobjectSeq) : ℝ := S.dg T + S.bν (S.cl T) z

abbrev SubobjectFamilyModPrime : Type := ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.Sub Unit

end Setup

end AbcFoundations.Heights
