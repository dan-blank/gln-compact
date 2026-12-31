import GaussianModel.MaassForms.Curve.Ideals.Jets
import GaussianModel.MaassForms.Curve.Ideals.Values

noncomputable section

namespace Maass.Curve

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Sheaf Filter Topology Function

variable {Ω : Lin} {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι κ : Type} [Finite ι] [Finite κ] {E E' A B : Divisor G P} {ε : ℝ}

section

variable [Tensor Ω] [Complete Ω] [IsRich Ω] {C : Curve Ω G P} (v : C.Var) {T T' : Frame Ω G P}

theorem Var.h0_K_le (m : T ∈ v.frames) (ψ : Profile G) (w) :
    v.h0 (T.K (ψ.about v.pt)) w ≤ T.unit * (max (T.width - ψ.mass) 0 * max (w - ψ.mass) 0) := Ideals.h0_K_le v m ψ w
theorem excess_box_le (m : T ∈ C.frames) (m' : T' ∈ C.frames) (d : Disjoint T.sites T'.sites) {ψ : Profile G} (p : 0 ≤ T.width) (a : A.mass ≤ T'.width)
    (h : ∀ x y, 0 < ψ.about x y → 0 < A x → ψ.about x y + A x ≤ E y) (f : ∀ u x, 0 < ψ u → 0 < A x → ψ.about x (u • x) = ψ u) :
    exc (T.box T' E A) (T.D T' ψ) ≤ T.unit * T'.unit * (ψ.mass * (T.width + T'.width - A.mass) + C.bound * ∫ g, ψ g ^ 2) :=
  Ideals.excess_box_le m m' d p a (fun u x p q => f u x p q ▸ h x _ (p.trans_eq (f u x p q).symm) q) fun x q => Ideals.injOn_of_about (f · x · q)

end

namespace Var.IsFunctionFieldOf

variable [World Ω] [IsRich Ω] {C : Curve Ω G P} {v : C.Var} (W : v.IsFunctionFieldOf) {T : Frame Ω G P} {X Y Y' : Ω.Sub ι}

theorem distAt_val (X : Ω.Sub ι) (p : 0 < ε) : ∀ᶠ α : Profile G in thin G, ∀ y, v.Rational y → distAt (W.div (α.about y)) X (v.val y X) ≤ ε :=
  Ideals.distAt_val W X p

theorem lenAt_tr (g : G) (d : v.Div E) (f : Mat ι κ) (X : Ω.Sub ι) : lenAt (W.div E) f (v.tr g X) = lenAt (W.div (g • E)) f X :=
  Ideals.lenAt_tr W g d f X
variable [Sheaves Ω]

theorem length_sub_excess_mem {Z : Ω.Sub κ} (m : T ∈ v.frames) (d : v.Div E) (b : Degrees.Bdl Y) (o : On T.sitesᶜ Y) (z : Degrees.Bdl Z) (o' : On T.sitesᶜ Z)
    (f : Mat ι κ) : len ((sheaf Y).map f) (sheaf Z ⊔ (ideal (W.div E)).pow κ) - exc ((v.Γ T Y).map f) (v.Γ T Z ⊔ (T.K E).pow κ) / T.unit ∈
      Set.Icc (-v.h1 Z (T.width - E.mass)) (v.h1 Y (T.width - E.mass)) := Ideals.length_sub_excess_mem_Icc W m d b o z o' f

theorem len_jets {s : Set (Divisor G P)} (u : Divisor.Uniform s) (M : ℝ) (p : 0 < ε) : ∀ᶠ α : Profile G in thin G, ∀ T ∈ v.frames, T.width ≤ M →
    ∀ E ∈ s, v.Div E → E.mass + α.mass ≤ T.width →
      let I := sheaf (T.K (α.about v.pt)) ⊔ sheaf (T.K E)
      let J := sheaf (T.K (α.about v.pt)) ⊔ sheaf (T.K 0) ⊓ ideal (W.div E)
      len I J + len J I ≤ ε * T.unit * α.mass := (Ideals.len_jets W u p).mono fun _ h T m _ => h T m

theorem K_vanishes (m : T ∈ v.frames) (d : v.Div E) (a : v.Div A) {γ : Profile G} (h : ∀ x y, 0 < γ.about x y → 0 < A x → γ.about x y + A x ≤ E y)
    (f : ∀ u x, 0 < γ u → 0 < A x → γ.about x (u • x) = γ u) :
    sheaf (T.K E) ≤ sheaf (T.K (γ.about v.pt)) ⊔ sheaf (T.K 0) ⊓ ideal (W.div A) :=
  (Ideals.K_vanishes W m d a (fun u x p q => f u x p q ▸ h x _ (p.trans_eq (f u x p q).symm) q) fun x q => Ideals.injOn_of_about (f · x · q)).le
    (Ideals.bdl_kernel_of_div W m v.div_zero) (T.K_le _) (T.K_le _)

theorem vanishes_of_isBox (m : T ∈ v.frames) (a : v.Div A) (b : v.Div B) {ψ : Profile G} (h : IsBox ψ A B) :
    sheaf (T.K (ψ.about v.pt)) ≤ sheaf (T.K A) ⊔ sheaf (T.K 0) ⊓ ideal (W.div B) :=
  (Ideals.vanishes_of_isBox W m a b h).le (Ideals.bdl_kernel_of_div W m v.div_zero) (T.K_le _) (T.K_le _)

end Var.IsFunctionFieldOf

end Maass.Curve
