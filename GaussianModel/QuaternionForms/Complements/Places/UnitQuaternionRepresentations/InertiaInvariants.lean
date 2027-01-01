import GaussianModel.QuaternionForms.Complements.Places.UnitQuaternionRepresentations.Representations

noncomputable section
set_option maxSynthPendingDepth 3
namespace QuaternionForms.Text.Spins
open Complex Spin MeasureTheory Module Factors TensorProduct
variable {G V W : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {π : Representation ℂ G V}

theorem unitary_tprod {ρ : Representation ℂ G W} (u : IsUnitaryRep π) (v : IsUnitaryRep ρ) : IsUnitaryRep (V := V ⊗[ℂ] W) (π.tprod ρ) := by
  refine ⟨fun g => (mapIsometry ⟨π g, u.norm g⟩ ⟨ρ g, v.norm g⟩).norm_map, fun x => ?_⟩
  induction x with
  | tmul x y => exact (mkL ℂ V W).continuous₂.comp₂ (u.continuous x) (v.continuous y)
  | add x y a b => simpa only [map_add] using a.fun_add b

variable [FiniteDimensional ℂ V]

def withSpin (π : Representation ℂ G V) (u : G →* S3) (n : ℕ) : Representation ℂ G (V ⊗[ℂ] Tensors n) := π.tprod ((spin n).comp u)

omit [TopologicalSpace G] in
theorem trace_withSpin (u n g) : (withSpin π u n g).trace ℂ _ = (π g).trace ℂ V * spinChar n (u g) :=
  (LinearMap.trace_tensorProduct' ..).trans (congrArg _ (trace_spin n _))

variable [MeasurableSpace G] [Scaled G]

end QuaternionForms.Text.Spins
