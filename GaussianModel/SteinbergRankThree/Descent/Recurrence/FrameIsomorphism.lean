import GaussianModel.SteinbergRankThree.Surface.Copies

noncomputable section

namespace SteinbergRankThree.Frame
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Maass.Copying SteinbergRankThree.Copying Filter Topology

variable {Ω : Lin} [Tensor Ω] {G : HaarGroup} {P : Type} [MulAction G P] {T U R : Frame Ω G P} {N X Y Z : Ω.Sub Unit}

structure Iso (T U : Frame Ω G P) where
  app : Ω.Sub Unit → Ω.Sub Unit
  (sites new : Set Site)
  countable : sites.Countable
  left : T.sites ⊆ sites
  right : U.sites ⊆ sites
  subset : new ⊆ sites
  disjoint : Disjoint T.sites new
  continuous : Continuous app
  on_app {S : Set Site} {X : Ω.Sub Unit} : On S X → On (sites ∪ S) (app X)
  app_inf (X Y : Ω.Sub Unit) : app (X ⊓ Y) = app X ⊓ app Y
  rk_app {X : Ω.Sub Unit} : On newᶜ X → X ≤ T.space → rk (app X) = U.unit / T.unit * rk X
  app_off {Y : Ω.Sub Unit} : On sitesᶜ Y → app Y = Y ⊓ U.space
  app_K (x ψ) : app (T.K x ψ) = U.K x ψ
  app_space : app T.space = U.space

namespace Iso

variable (f : T.Iso U)

@[simps!] def translate (u : G) : (T.translate u).Iso (U.translate u) := { f with app_K _ _ := f.app_K .. }

theorem on_inv {S : Set Site} {g : Equiv.Perm Site} (x : On (g '' S)ᶜ X) : On Sᶜ (perm g⁻¹ X) := by
  simpa [← Set.image_compl_eq g.bijective, Set.image_image] using On.image x g⁻¹

@[simps] def move (g : Equiv.Perm Site) : (T.move g).Iso (U.move g) where
  app X := perm g (f.app (perm g⁻¹ X))
  sites := g '' f.sites
  new := g '' f.new
  countable := f.countable.image g
  left := Set.image_mono f.left
  right := Set.image_mono f.right
  subset := Set.image_mono f.subset
  disjoint := (Set.disjoint_image_iff g.injective).2 f.disjoint
  continuous := by have := f.continuous; fun_prop
  on_app x := by simpa [Set.image_union, Set.image_image] using On.image (f.on_app (On.image x g⁻¹)) g
  app_inf := by simp [f.app_inf]
  rk_app x l := by simpa using f.rk_app (on_inv x) (by simpa using (perm g⁻¹).mono l)
  app_off y := by simp [f.app_off (on_inv y)]
  app_K := by simp [f.app_K]
  app_space := by simp [f.app_space]

theorem mono (l : X ≤ Y) : f.app X ≤ f.app Y := inf_eq_left.1 (by rw [← f.app_inf, inf_eq_left.2 l])

variable [Complete Ω]

variable [IsRich Ω] {S B : Set Site}

end Iso

variable (G P) in
def allKeys : Ultrafilter (Finset (Key G P) × ℕ) := open Classical in .of (atTop ×ˢ atTop)

theorem allKeys_le : (allKeys G P : Filter (Finset (Key G P) × ℕ)) ≤ atTop ×ˢ atTop := open Classical in Ultrafilter.of_le _

instance : Unbounded (allKeys G P : Filter (Finset (Key G P) × ℕ)) := ⟨⟨Prod.snd, tendsto_snd.mono_left allKeys_le⟩⟩

end SteinbergRankThree.Frame
