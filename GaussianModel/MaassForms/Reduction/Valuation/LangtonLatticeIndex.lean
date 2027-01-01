import GaussianModel.MaassForms.RemoteFields.Depth.Basic
import GaussianModel.Foundations.Motives.Reductions.Basic

namespace Maass.Reduction.Valuation
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers Lin.Sub Sheaf Filter Topology MeasureTheory
open Set (Ioi)
noncomputable section

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {F G : L.Sheaf ι} {I Λ : L.Sheaf Unit} {B X : L.Sub ι} {a η : ℝ}

theorem locLen_anti (l : F ≤ G) (s : sat F = sat G) : ∀ᵐ v : L.Place, locLen G v ≤ locLen F v := by
  filter_upwards [ae_integrableOn_tail F, ae_integrableOn_tail G] with v f g
  exact integral_mono g f fun a => by simpa [sheafCorank, s] using tail_anti l v a

theorem locLen_sup_add_inf (s : sat F ≤ sat G) : ∀ᵐ v, locLen (F ⊔ G) v + locLen (F ⊓ G) v = locLen F v + locLen G v := by
  have prod (F : L.Sheaf ι) : ∀ᵐ v, locLen (F.prod G) v = locLen F v + locLen G v := by
    filter_upwards [ae_integrableOn_tail F, ae_integrableOn_tail G] with v i j
    simp only [locLen, tail_prod, cork_prod_eq_add, add_sub_add_comm]; exact integral_add i j
  have ker : (F ⊓ G).prod G ⊓ .ker (.fst + .snd) = F.prod G ⊓ .ker (.fst + .snd) := by
    refine le_antisymm (by gcongr; simp) fun x ⟨⟨f, g⟩, k⟩ => ⟨⟨⟨f, ?_⟩, g⟩, k⟩
    exact show Mat.fst.app x ∈ G from
      eq_neg_of_add_eq_zero_left (show Mat.fst.app x + Mat.snd.app x = 0 by simpa using k) ▸ neg_mem (show Mat.snd.app x ∈ G from g)
  filter_upwards [locLen_exact (F := (F ⊓ G).prod G) (G := F.prod G) (.fst + .snd) (by gcongr; simp) (by simp [s]), prod F, prod (F ⊓ G)] with v h _ _
  rw [ker, ← Lin.Sub.sup_eq_map, ← Lin.Sub.sup_eq_map, sup_eq_right.2 inf_le_right] at h; linarith

theorem cork_eq_zero_of_sat_eq_top (f : sat F = ⊤) : sheafCorank F = 0 := by simp [sheafCorank, f]

structure Presented (N : SubField L) where
  ι : Type
  [finite : Finite ι]
  B : L.Sub ι
  f : Mat ι Unit
  mem : N B
  bdl : Bdl B
  full : B.map f = ⊤

attribute [instance] Presented.finite

def index (s : Finset (L.Sub Unit)) (Λ : L.Sheaf Unit) (v : L.Place) : ℝ := ∑ K ∈ s, locLen (sheaf K ⊓ Λ) v - locLen Λ v

end
end Maass.Reduction.Valuation
