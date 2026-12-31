import GaussianModel.MaassForms.HardSubspace.Separating
import GaussianModel.MaassForms.RichFields.Stack
import GaussianModel.Foundations.Flag.Map

noncomputable section
namespace Maass.HardSubspace₂
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Set
variable {L : Lin} {ι κ : Type} [Finite ι] [Finite κ]

def Unimodular (g : Mat ι ι) : Prop := ∀ (M : Type) [AddCommGroup M], Function.Bijective (g.app (M := M))

section
variable [Ranked L]

variable (κ) in
def repeats : GaussianFoundations.Flag.Map (L.Sub ι) (L.Sub (κ × ι)) := .ofScale (right κ) (fun _ _ h => pi_mono fun _ => h) (by ext; simp) _ rk_right

def Unimodular.map {g : Mat ι ι} (h : Unimodular g) : GaussianFoundations.Flag.Map (L.Sub ι) (L.Sub ι) :=
  .ofRk (Lin.Sub.map g) (fun _ _ => Lin.Sub.map_mono g) (top_unique fun x _ => by simpa using (h _).2 x)
    fun _ => rk_map_eq fun _ _ e => (h _).1 (by simpa)

def displacement (y : GaussianFoundations.Flag (L.Sub ι)) {g : Mat (κ × ι) (κ × ι)} (h : Unimodular g) : ℝ :=
  (y.map (repeats κ)).d2 ((y.map (repeats κ)).map h.map) / √(Nat.card (κ × ι))

omit [Finite ι] in
theorem unimodular_swap : Unimodular (.pull (Prod.swap : ι × ι → _)) := fun _ _ => Function.Involutive.bijective fun _ => by simp

theorem moved_le_one (X : L.Sub ι) (g : Mat (κ × ι) (κ × ι)) : moved X g ≤ 1 :=
  div_le_one_of_le₀ ((excess_le_rk₂ ..).trans ((rk_le_card _).trans (by simp))) (by positivity)

end

variable [Tensor L] [Complete L] {k : SubField L}

end Maass.HardSubspace₂
