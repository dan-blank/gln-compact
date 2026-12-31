import GaussianModel.SteinbergRankThree.Surface.FunctionField
import GaussianModel.SteinbergRankThree.Surface.Variety.Defs

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {F Ω : Lin} [Tensor F] [Tensor Ω] {ι κ : Type} [Finite ι] [Finite κ] (x : Galois.Point F Ω)

theorem excess_relImage_point_le_rk_sub (R : F.Sub (ι ⊕ κ)) (X : F.Sub ι) :
    exc ((x R).relImage (x X)) (x (R.relImage X)) ≤ rk ((x X).comap .fst ⊓ x R) - rk (X.comap .fst ⊓ R) := by
  have l : x (X.comap .fst ⊓ R) ≤ (x X).comap .fst ⊓ x R := le_inf (x.le_comap inf_le_left) (x.mono inf_le_right)
  have m : (x (X.comap .fst ⊓ R)).map .snd ≤ x (R.relImage X) := map_le_iff.2 (x.le_comap (map_le_iff.1 le_rfl))
  grw [← m, relImage, excess_map_le₃, excess_eq_rank_sub_rank_inf₂, inf_eq_right.2 l, x.rk_eq]

variable [Complete F] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface F G P} (v : S.Var)

def KeepsConst : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃X Y : F.Sub ι⦄, v.const X → v.const Y → rk (X ⊔ Y) ≤ rk (x X ⊔ x Y)

variable {x v}

abbrev KeepsConst.emb (h : KeepsConst x v) : PartialFieldEmb v.const Ω := (x.toPPoint _).toPartialFieldEmb h

theorem KeepsConst.emb_apply (h : KeepsConst x v) (X : F.Sub ι) : x X = h.emb X := rfl

theorem KeepsConst.of_over {L : Lin} [Tensor L] [Complete L] {c : SitedFieldEmbedding L F} {e : SitedFieldEmbedding L Ω} (h : v.const = c.range) (o : x.Over c e) :
    KeepsConst x v := fun ι _ X Y a b => by
  obtain ⟨X, rfl⟩ : ∃ Y, c Y = X := by simpa using h.le a
  obtain ⟨Y, rfl⟩ : ∃ X, c X = Y := by simpa using h.le b
  rw [o.eq, o.eq, ← e.map_sup, ← c.map_sup, e.rk_eq, c.rk_eq]

theorem KeepsConst.rk_map_le (h : KeepsConst x v) (b : ∀ (n : ℕ) (T : Fin n → Frame F G P) ψ X, (∀ i, T i ∈ v.frames ∧ S.Fits (T i) (ψ i)) →
    v.const X → rk (x (Frame.block T ψ v.pt) ⊓ x X) ≤ rk (Frame.block T ψ v.pt ⊓ X)) {A : F.Sub ι} (a : v.field A) (g : Mat ι κ) :
    rk (A.map g) ≤ rk ((x A).map g) := le_of_forall_pos_le_add fun ε e => by
  obtain ⟨n, T, ψ, R, f, r, d⟩ := v.exists_expr_fits a univ_mem (half_pos e)
  have b {X} (c : v.const X) : rk (x (Frame.block T ψ v.pt) ⊓ h.emb X) = rk (Frame.block T ψ v.pt ⊓ X) :=
    (b n T ψ X (fun i => ⟨(f i).1, (f i).2.1⟩) c).antisymm (x.le_rk_inf ..)
  generalize Frame.block T ψ v.pt = B at b d
  have l : (x R).relImage (x B) ≤ x (R.relImage B) := by
    refine excess_eq_zero₂.1 (le_antisymm ((excess_relImage_point_le_rk_sub ..).trans ?_) (exc_nonneg ..))
    rw [PSpec.rk_comap_fst_inf, PSpec.rk_comap_fst_inf, h.emb_apply R, ← h.emb.map_map _ r, ← h.emb.map_comap _ r, b (Class.map _ r),
      h.emb.rk_eq (Class.comap _ r), sub_self]
  have s : v.const ((relOfMat g).relComp R) := Class.relComp _ (Class.relOfMat ..) r
  have k : rk ((h.emb ((relOfMat g).relComp R)).relImage (x B)) = rk (((relOfMat g).relComp R).relImage B) := by
    rw [rk_relImage, rk_relImage, ← h.emb.map_map _ s, ← h.emb.map_comap _ s, ← h.emb.map_comap _ s, b (Class.map _ s), b (Class.comap _ s),
      h.emb.rk_eq (Class.comap _ s)]
  rw [h.emb.map_relComp (Class.relOfMat ..) r] at k
  have k : rk ((R.relImage B).map g) ≤ rk ((x (R.relImage B)).map g) := by grw [← l, h.emb_apply R]; simpa using k.ge
  have p := (abs_le.1 ((abs_rk_sub_le ..).trans ((dist_map_le g ..).trans d.le))).2
  have q := (abs_le.1 ((abs_rk_sub_le ..).trans ((dist_map_le g ..).trans ((x.dist_le ..).trans d.le)))).1
  linarith

end SteinbergRankThree.Gauss
