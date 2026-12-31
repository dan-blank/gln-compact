import GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.Representation.Cochains

noncomputable section

namespace SteinbergRankThree.Picard.Wild.Eigen

open Filter Topology MeasureTheory InnerProductSpace BoundedContinuousFunction Descent.Representation
open scoped MatrixGroups

variable [Datum] (f : SteinbergForm)

abbrev Fn := Gt × GL (Fin 3) ℚ_[ℓ] →ᵇ ℂ

def shift (g : Gt) : Fn →L[ℂ] Fn := compContinuousCLM ℂ ℂ ⟨fun x => (x.1 * g, x.2), by fun_prop⟩

@[simp] theorem shift_apply (g F x) : shift g F x = F (x.1 * g, x.2) := rfl

@[simp] theorem shift_one (F) : shift 1 F = F := by ext; simp

def ofForm : Fn := .ofNormedAddCommGroup (fun x => f.φ x.1 x.2) (by fun_prop) 1 fun _ => f.norm_le ..

@[simp] theorem ofForm_apply (x) : ofForm f x = f.φ x.1 x.2 := rfl

def span : Submodule ℂ Fn := (Submodule.span ℂ (.range (shift · (ofForm f)))).topologicalClosure

instance : CompleteSpace (span f) := Submodule.topologicalClosure.completeSpace _

def point : C(AllPlacesGroup₂, Gt × GL (Fin 3) ℚ_[ℓ]) :=
  ⟨fun x => (G.toGt x.1, x.2), G.isOpenEmbedding_toGt.continuous.prodMap Matrix.SpecialLinearGroup.continuous_toGL⟩

variable {f} {F F' : Fn} (m : F ∈ span f) (m' : F' ∈ span f)

section

include m

theorem apply_eq (A B : Fn →L[ℂ] ℂ) (h : ∀ g, A (shift g (ofForm f)) = B (shift g (ofForm f))) : A F = B F :=
  A.eqOn_closure_span (Set.forall_mem_range.2 h) m

theorem left (δ h s) : F (toGt δ * h, unitMat δ * s) = F (h, s) := apply_eq m (evalCLM ℂ _) (evalCLM ℂ _) fun g => by simp [mul_assoc, f.left]

end

def restrict : Fn →L[ℂ] Lp ℂ 2 Γ.prob := toLp 2 Γ.prob ℂ ∘L compContinuousCLM ℂ ℂ point

include m

end SteinbergRankThree.Picard.Wild.Eigen
