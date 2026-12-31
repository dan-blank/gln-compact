import AbelianVarieties.PadicPeriodBound.GradedLattices.StabiliserUpperBound
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.UniformVariables.LimitCalculus

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundGradedLattices
open AbcFoundations HCone HeightLimitLattices
universe u v
open MumfordTateTateForms MumfordTateTateForms.Q Setup PeriodBoundGradedLattices.Arena HeightLimitLattices.Ca Tower.Sight
namespace Ca
variable {K : IntermediateField ℚ ℂ} {nn : ℕ} {Δ : Cusped K nn} {J : Type} [Fintype J] {j : J → ℕ} {Cr : Carrier nn j} {s : ℕ}
variable {A : Arith} {E : Big A Δ Cr s} (O : E.Eye) {Lk : E.Ar.Lk O.V}
open Classical

def Ph : O.V.Mat := fun i p => ((E.dat i).Φ (O.γ i p)).1
def JetFrameMatrix₂ (E : Big A Δ Cr s) (i : Cr.ι) (a : Fin E.X.nu) : E.Ar.X.reg.tower.Mat := fun n => (E.dat n).Θ i a
abbrev P0 (E : Big A Δ Cr s) : E.Ar.Pl.Y := E.Ar.Pl.pt (kap E.D.R₁ 1)
variable {O}
def Fx (Lk : E.Ar.Lk O.V) (t : O.V.Mat) : Prop := Tame t ∧ Lk.act t (Lk.φ.fam fun _ => P0 E) = Lk.φ.fam fun _ => P0 E
theorem Fx.mul {t t' t'' : O.V.Mat} (a : Fx Lk t) (b : Fx Lk t') (e : ∀ i p, t'' i p = t i p * t' i p) : Fx Lk t'' :=
  ⟨Wb.tame_mul a.1 b.1 (.of_forall e), by rw [Lk.act_mul _ _ _ a.1 b.1 (.of_forall e), b.2, a.2]⟩
def jetFrameReduction (Lk : E.Ar.Lk O.V) (x : E.Ar.W.X) : Lk.Y := Lk.act (Ph O) (Lk.red x)
end Ca
end PeriodBoundGradedLattices
