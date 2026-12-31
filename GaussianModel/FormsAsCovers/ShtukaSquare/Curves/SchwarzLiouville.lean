import GaussianModel.FormsAsCovers.ShtukaSquare.Curves.Liouville
import GaussianModel.AllRanks.Units.SmoothCells
noncomputable section
namespace FormsAsCovers.Blur.Curves
open Grand GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms Set Filter Topology MeasureTheory
open Maass (Profile)
open FunField
open scoped Pointwise
variable {E L : Type} [VField E] [VField L] {n : ℕ} [NeZero n] {B Q : Set (V n)}

omit [NeZero n] in
theorem isCompact_sub (b : IsCompact B) (q : IsCompact Q) : IsCompact (B - Q) := by simpa only [sub_eq_add_neg] using b.add q.neg

theorem exists_room (b : IsCompact B) : ∃ K, IsCompact K ∧ B - B ⊆ K ∧ (∀ u, Ball.gauge n u ≠ 0 → u ∈ K) ∧ (interior K \ {0}).Nonempty := by
  obtain ⟨u, z⟩ := exists_ne (0 : V n)
  obtain ⟨K, c, s⟩ := exists_compact_superset (((isCompact_sub b b).union (Ball.gauge n).2).insert u)
  exact ⟨K, c, fun _ m => interior_subset (s (.inr (.inl m))), fun _ m => interior_subset (s (.inr (.inr (subset_tsupport _ m)))), u, s (.inl rfl), z⟩

theorem origin_K {A : Maass.Curve (lin E) (FarGroup n) (FarGroup n)} {F : FunField (lin L) (FarGroup n)} [F.Line] {e : A.Ext F.curve} {j : E →ᵥ L} {T} (z : e.pt 1 = 0)
    (m : T ∈ A.frames) (t : e.frame T ∈ F.var.frames) (he : ∀ X : (lin E).Sub Unit, e.emb X = F.emb (linEmb j.toOpHom X)) (ψ) :
    (F.point 0).K (e.frame T) ψ = linEmb j.toOpHom (T.K ψ) := by
  rw [← F.emb.eq_iff, emb_origin t, ← z, e.K_about m, he, show ψ.about (1 : FarGroup n) = ψ by ext; simp]

end FormsAsCovers.Blur.Curves
