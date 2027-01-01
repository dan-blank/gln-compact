import GaussianModel.MaassForms.Automorphic.AdelicLift.HalfPlaneAction

noncomputable section
namespace Maass.Automorphic.Lift
open Adelic UpperHalfPlane Filter Topology MeasureTheory Set CongruenceSubgroup
open scoped MatrixGroups
variable {ℓ : ℕ} [Fact ℓ.Prime] {M N : ℕ} {E : Type} {F F' : Edges ℓ → E} {f : ℍ → E}

def Invariant (N : ℕ) (f : ℍ → E) : Prop := ∀ γ ∈ Gamma0 N, ∀ z : ℍ, f (γ • z) = f z

theorem Invariant.shift (h : Invariant M f) (z : ℍ) : f ((1 : ℝ) +ᵥ z) = f z := modular_T_smul z ▸ h _ (mem_Gamma0.2 (dvd_zero _)) z

theorem Invariant.map (h : Invariant M f) {E' : Type} (l : E → E') : Invariant M fun z => l (f z) := fun γ m z => congrArg l (h γ m z)

theorem dense_real : DenseRange fun r => (real (ℓ := ℓ) r : Edges ℓ) := QuotientGroup.mk_surjective.forall.2 fun g => mem_closure_iff_nhds.2 fun s m => by
  have c : Continuous fun u => (((fin u)⁻¹ * g : G ℓ) : Edges ℓ) := continuous_quot_mk.comp (by fun_prop)
  obtain ⟨M, n, l⟩ := hasBasis_principal.mem_iff.1 (c.tendsto' 1 g (by simp) m)
  obtain ⟨_, ⟨u, a, rfl⟩, r, γ, b, rfl⟩ := exists_level_real (ne_zero n) g
  exact ⟨_, l a, r, by simp only [mul_assoc, inv_mul_cancel_left, QuotientGroup.mk_mul_of_mem _ b]⟩

variable [NormedAddCommGroup E]

structure Over (F : Edges ℓ → E) (f : ℍ → E) : Prop where
  continuous : Continuous F
  eq (r) : F (real (ℓ := ℓ) r) = f (r⁻¹ • I)

namespace Over

theorem unique (h : Over F f) (k : Over F' f) : F = F' := dense_real.equalizer h.1 k.1 (funext fun r => (h.2 r).trans (k.2 r).symm)

theorem norm_le (h : Over F f) {C} (b : ∀ z, ‖f z‖ ≤ C) (x) : ‖F x‖ ≤ C :=
  dense_real.induction_on x (isClosed_le h.1.norm continuous_const) fun r => h.2 r ▸ b _

end Over

end Maass.Automorphic.Lift
