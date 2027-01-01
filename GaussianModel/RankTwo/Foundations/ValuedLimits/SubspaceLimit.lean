import GaussianModel.RankTwo.Foundations.ValuedLimits.TestDistance
import GaussianModel.MaassForms.RichFields.UltralimitMaps

noncomputable section
namespace RankTwoForms.ValuedLimit
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {I ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {𝒰 : Ultrafilter I} {F : I → Lin} [∀ i, Tensor (F i)] {t : ∀ i, Tests (F i)}
  (V : ValuedLimit 𝒰 F t) {S : Set Site} {c : ℝ}

section
variable (X Y : ∀ i, (F i).Sub ι) (Z : ∀ i, (F i).Sub κ) (Q : ∀ i, (F i).Sub Unit) [HasLim X] [HasLim Y] [HasLim Z] [HasLim Q]

@[simp] theorem lim_top : V.lim (fun i => (⊤ : (F i).Sub ι)) = ⊤ := by simp [lim]
@[simp] theorem lim_bot : V.lim (fun i => (⊥ : (F i).Sub ι)) = ⊥ := by simp [lim]
@[simp] theorem lim_prod : V.lim (fun i => (X i).prod (Z i)) = (V.lim X).prod (V.lim Z) := by simp [lim]
@[simp] theorem lim_reindex (e : ι ≃ κ) : V.lim (fun i => (X i).reindex e) = (V.lim X).reindex e := by simp [lim]
@[simp] theorem lim_left : V.lim (fun i => (X i).left κ) = (V.lim X).left κ := by simp [lim]
@[simp] theorem lim_right : V.lim (fun i => (X i).right κ) = (V.lim X).right κ := by simp [lim]
@[simp] theorem lim_pow : V.lim (fun i => (Q i).pow κ) = (V.lim Q).pow κ := by simp [lim]
@[simp] theorem lim_perm (g) : V.lim (fun i => perm g (X i)) = perm g (V.lim X) := by simp [lim]

@[simp] theorem lim_pi (X : ∀ i, α → (F i).Sub ι) [∀ a, HasLim (X · a)] :
    V.lim (fun i => Lin.Sub.pi (X i)) = .pi fun a => V.lim (X · a) := by simp [lim]

@[simp] theorem lim_sigma {ι : α → Type} [∀ a, Finite (ι a)] (X : ∀ i a, (F i).Sub (ι a)) [∀ a, HasLim (X · a)] :
    V.lim (fun i => sigma (X i)) = sigma fun a => V.lim (X · a) := by simp [lim]

@[simp] theorem lim_comap_fst : V.lim (fun i => (X i).comap (.fst : Mat (ι ⊕ κ) ι)) = (V.lim X).comap .fst := by
  rw [lim, ultralimit_comap]; exact V.point.map_comap_fst _

@[simp] theorem lim_comap_snd : V.lim (fun i => (X i).comap (.snd : Mat (κ ⊕ ι) ι)) = (V.lim X).comap .snd := by
  rw [lim, ultralimit_comap]; exact V.point.map_comap_snd _

@[simp] theorem lim_relSymm (R : ∀ i, (F i).Sub (ι ⊕ κ)) [HasLim R] : V.lim (fun i => (R i).relSymm) = (V.lim R).relSymm := by
  rw [lim, ultralimit_relSymm]; exact V.point.map_relSymm _

@[simp] theorem lim_relOfMat (f : Mat ι κ) : V.lim (fun _ => relOfMat f) = relOfMat f := by
  rw [lim, ultralimit_relOfMat]; exact V.point.map_relOfMat f

theorem rk_lim (X : ∀ i, (F i).Sub ι) : rk (V.lim X) = rk (ulim 𝒰 X) := V.point.rk_eq _

theorem tendsto_rk : Tendsto (fun i => rk (X i)) 𝒰 (𝓝 (rk (V.lim X))) := V.rk_lim X ▸ tendsto_rk_ultralimit 𝒰 X

end

variable {X Y : ∀ i, (F i).Sub ι} {Z : ∀ i, (F i).Sub κ} {Q : ∀ i, (F i).Sub Unit} [HasLim X] [HasLim Y] [HasLim Z] [HasLim Q]

theorem lim_mono (h : ∀ᶠ i in 𝒰, X i ≤ Y i) : V.lim X ≤ V.lim Y := V.point.mono (ultralimit_mono₄ h)

@[gcongr] theorem lim_le_lim (h : ∀ i, X i ≤ Y i) : V.lim X ≤ V.lim Y := V.lim_mono (.of_forall h)

end RankTwoForms.ValuedLimit
