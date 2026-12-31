import GaussianModel.SteinbergRankThree.Separation.DiagonalIdeals
import GaussianModel.SteinbergRankThree.Surface.Copies
import GaussianModel.SteinbergRankThree.Surface.Extension.Basic
import GaussianModel.SteinbergRankThree.Surface.Extension.GroundFieldEmbeddings

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {G : HaarGroup} {P P' : Type} [MulAction G P] [MulAction G P']
  {S : Surface Ω G P} {S' : Surface Ω' G P'} {F : S.Ground} {F' : S'.Ground} {I : Type} {V : Set G} {b C : ℝ}

namespace Frame

inductive Alike (T : I → Frame Ω G P) (U : I → Frame Ω' G P') (V : Set G) (b : ℝ) : Ω.Sub Unit → Ω'.Sub Unit → Prop
  | space (i) : Alike T U V b (T i).space (U i).space
  | D (i j) {ψ : Profile G} (s : tsupport ψ ⊆ V) (w : ∀ k, b * ψ.peak ≤ (U k).width) (n : i ≠ j := by decide) :
      Alike T U V b ((T i).D (T j) ψ) ((U i).D (U j) ψ)
  | inf {X Y X' Y'} : Alike T U V b X Y → Alike T U V b X' Y' → Alike T U V b (X ⊓ X') (Y ⊓ Y')
  | sup {X Y X' Y'} : Alike T U V b X Y → Alike T U V b X' Y' → Alike T U V b (X ⊔ X') (Y ⊔ Y')

variable {s : Set (Frame Ω G P)} {s' : Set (Frame Ω' G P')}

theorem Alike.hom (f : F.Hom F') {T : I → Frame Ω G P} (m : ∀ i, T i ∈ F.frames) (d : Pairwise fun i j => Disjoint (T i).sites (T j).sites) {X Y}
    (a : Alike T (fun i => f.frame (T i)) S.nhd S.bound X Y) : F.const X ∧ f.emb X = Y := by
  induction a with
  | space i => exact ⟨F.const_space (m i), f.map_space (m i)⟩
  | @D i j ψ s w n =>
    have k i : S.Fits (T i) ψ := ⟨F.subset (m i), s, by simpa [f.width_eq (m i)] using w i⟩
    exact ⟨F.const_D (m i) (m j) (d n) (k i) (k j), by simpa using f.map_D (m i) (m j) (d n) (k i) (k j)⟩
  | inf _ _ a b => exact ⟨F.const.inf a.1 b.1, by rw [f.emb.map_inf a.1 b.1, a.2, b.2]⟩
  | sup _ _ a b => exact ⟨F.const.sup a.1 b.1, by rw [f.emb.map_sup a.1 b.1, a.2, b.2]⟩

theorem Alike.symm {T : I → Frame Ω G P} {U : I → Frame Ω' G P'} {X Y} (a : Alike T U V b X Y) (e : ∀ i, (U i).width = (T i).width) : Alike U T V b Y X :=
  a.rec .space (fun i j _ s w n => .D i j s (fun k => e k ▸ w k) n) (fun _ _ => .inf) fun _ _ => .sup

end Frame

end SteinbergRankThree
