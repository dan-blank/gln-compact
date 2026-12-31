import GaussianModel.Foundations.LargeExtensions.Splitting.CommutingTilts
import GaussianModel.Foundations.LargeExtensions.Splitting.FreeObjectsToBundles
import GaussianModel.Foundations.LargeExtensions.Roots.AlgebraicallyClosed

noncomputable section
namespace GaussianFoundations.Splitting
open Lin.Sub Galois Roots Topology MeasureTheory
open Filter hiding map comap
variable {L Ω : Lin} [World L] {ι : Type} [Finite ι] {T : Set Site} {B C : L.Sub ι} {F' F : L.Sub Unit}

theorem C4.piece (h : C4 L) {t : Tilt (L.Sub ι)} (o : t.All (On Tᶜ).Mem) (f' : On T F') (f : On T F) (p : IsSubbundlePair F' F) (c : Bdl C) (s w : ℝ) :
    t.deg 0 (C ⊓ F.pow ι) - t.deg 0 (C ⊓ F'.pow ι) + (w - s) * (rk (C ⊓ F.pow ι) - rk (C ⊓ F'.pow ι)) ≤
      (rk F - rk F') * t.h0 0 w + h0 F' F (-s) * Nat.card ι := by
  have k := (h 0 0 o (t' := .nil) ⟨⟩ (On _).bot (On _).top (by simpa) (by simpa) whole p).symm
  have b := Bdl.left (κ := Unit) c
  have r := k.pair.inf (.refl b)
  have e (F : L.Sub Unit) : F.right ι ⊓ C.left Unit = (C ⊓ F.pow ι).left Unit := by rw [left_inf, pow_left, ← pow_right, pow_unit, inf_comm]
  have n : (Tilt.nil.hn 0).h0 F' F (-s) = h0 F' F (-s) := by simp [h0, HarderNarasimhanLattice.h0, Tilt.deg]
  have := ((HarderNarasimhanLattice.le_h0 _ r r.2 r.le le_rfl _).trans (HarderNarasimhanLattice.h0_inf_le _ k.pair b _)).trans (k.h0_le_add s (w - s))
  simpa [e, n, Tilt.deg, Tilt.tens, ← left_inf, ht_left (Bdl.inf c (Bdl.pow p.1)), ht_left (Bdl.inf c (Bdl.pow p.2))] using this

variable [Tensor Ω] [Complete Ω] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  {j : SitedFieldEmbedding L Ω} (c4 : C4 L)
include c4

end GaussianFoundations.Splitting
