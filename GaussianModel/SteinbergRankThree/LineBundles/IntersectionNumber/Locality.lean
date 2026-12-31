import GaussianModel.SteinbergRankThree.LineBundles.IntersectionNumber.Colourings
import GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.Weights
import GaussianModel.SteinbergRankThree.LineBundles.Curves.TopIntersection.Main

noncomputable section

namespace SteinbergRankThree.Bundles.Curves.NefGradedModule.IsTop

open Half Lam Set MeasureTheory Function Number

variable {R : Type*} [Ring R] [Length R]

section
variable {M : Weights} {T : NefGradedModule M R} {B : M.Vert →+ MultilinearMap ℤ (fun _ : Fin 6 => M.Λ) ℝ} (h : T.IsTop B) (D D' : M.Λ)

def form : Form M.wt :=
  have swap {δ μ ν} (i j) (e : ∀ k, ν (Equiv.swap i j k) = μ k) : B δ μ = B δ ν := funext e ▸ h.perm ..
  have a δ w x y z : B δ ![w, x, D, y, z, D'] = B δ ![x, w, D, y, z, D'] := swap 0 1 fun k => by fin_cases k <;> rfl
  have b δ w x y z : B δ ![w, x, D, y, z, D'] = B δ ![w, y, D, x, z, D'] := swap 1 3 fun k => by fin_cases k <;> rfl
  have c δ w x y z : B δ ![w, x, D, y, z, D'] = B δ ![w, x, D, z, y, D'] := swap 3 4 fun k => by fin_cases k <;> rfl
  { map := .mk' (fun δ => .mk' (fun w => .mk' (fun x => .mk' (fun y => .mk' (fun z => B δ ![w, x, D, y, z, D'])
      fun _ _ => by iterate 3 rw [c δ w x y, b δ w x, a δ w]
                    exact (B δ).cons_add ..)
      fun _ _ => AddMonoidHom.ext fun z => by
        change B δ _ = B δ _ + B δ _
        iterate 3 rw [b δ w x, a δ w]
        exact (B δ).cons_add ..)
      fun _ _ => by
        ext y z; change B δ _ = B δ _ + B δ _
        iterate 3 rw [a δ w]
        exact (B δ).cons_add ..)
      fun _ _ => by ext; exact (B δ).cons_add ..)
      fun _ _ => by ext; exact congr($(B.map_add ..) _)
    swap₀ δ ε x y z := by
      have := h.exchange δ ε (Fin.cons 0 ![x, D, y, z, D']) 0
      rwa [Fin.update_cons_zero, Fin.update_cons_zero] at this
    swap₁ := a
    swap₂ := b
    swap₃ := c }

@[simp] theorem form_map (δ w x y z) : (h.form D D').map δ w x y z = B δ ![w, x, D, y, z, D'] := rfl

end

variable [Datum] {P Γ H P' Γ' H' I : Type} [Leaf P] [Group Γ] [MulAction Γ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Γ H]
  [Leaf P'] [Group Γ'] [MulAction Γ' P'] [TopologicalSpace H'] [MeasureSpace H'] [MulAction Γ' H'] [LeafAction P' Γ'] [IsLamination P Γ H] [Finite I]
  {F : Fibred P Γ H P' Γ' H' I} {T : NefGradedModule F.weights R}

end SteinbergRankThree.Bundles.Curves.NefGradedModule.IsTop
