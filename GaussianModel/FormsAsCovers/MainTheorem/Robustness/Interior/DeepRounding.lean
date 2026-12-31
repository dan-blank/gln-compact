import GaussianModel.FormsAsCovers.MainTheorem.Robustness.Interior.NearbySubquotients
import GaussianModel.FormsAsCovers.MainTheorem.Robustness.Interior.TwistLipschitz
import GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.NearlyRegularModule
import GaussianModel.Ramanujan.LengthCategory.CauchyUltraproductComplete

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Inner
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology QuaternionForms Hodge Set
open Grand.Limit (Divisors IsConvex)
open Language.Thick (coh)
open scoped ENNReal

open Limits
open Ranks (koszulHomologyLength₃)
open _root_.FormsAsCovers.Summit.Transport.Frame (irreg irreg_nonneg)

variable {P ι : Type} [Divisors P] {d K N : ℕ} {X : Summit.Model P d} {η ε m : ℝ} {𝒰 : Ultrafilter ι}

namespace Cover
variable (C : Cover X)

abbrev Mod := GrMod (C.Y.all.deg C.H) (GenericFibreTheory.Rational.Spaces C.Fᵐᵒᵖ)

def Spans (M : C.Mod) (Q : C.Cx) (S : Set (Deg C.H)) (ε : ℝ) : Prop :=
  ∃ (T : C.Mod) (u : T ⟶ M) (v : T ⟶ coh 0 Q), ∀ c ∈ S, isoError (u.app c) + isoError (v.app c) + irreg Q c ≤ ε

variable {C}

theorem Spans.twist {M Q S} (h : C.Spans M Q S ε) (g) : C.Spans (M.twist g) ((Shear.tw _ _ g).obj Q) {c | c + g ∈ S} ε := by
  obtain ⟨T, u, v, k⟩ := h
  obtain ⟨e⟩ : Nonempty (coh 0 ((Shear.tw _ _ g).obj Q) ≅ (coh 0 Q).twist g) := Rate.Fast.rows_tw 0 g Q
  refine ⟨T.twist g, (GrMod.twistF _ _ g).map u, (GrMod.twistF _ _ g).map v ≫ e.inv, fun c m => le_of_eq_of_le ?_ (k _ m)⟩
  rw [Frame.irreg_tw]
  exact congrArg (_ + · + _) (isoError_comp_iso (v.app (c + g)) ((GrMod.eval _ _ c).mapIso e).inv)

end Cover

variable {C : ι → Cover X} {Z : ∀ i, Set (Form ((C i).Y.all.deg (C i).H))} {h : ∀ i, Deg (C i).H} {am : ∀ i, IsAmple (C i).A (h i)} {M M' : ∀ i, (C i).Mod}
  {σ : (∀ i, (C i).Mod) → ℝ} {t : ∀ i, (C i).Cx → ℝ} {Q : ∀ i, (C i).Cx}

variable (𝒰 N h M) in
def Bounded : Prop := ∃ m, ∀ᶠ i in 𝒰, ∀ n ∈ Finset.Icc 1 N, len ((M i).obj (n • h i)) ≤ m

theorem Bounded.isFit_of_bounded (b : Bounded N 𝒰 h M) : Ranks.IsFit 𝒰 (L := fun i => (C i).stage (Z i) (am i)) N M := b.imp fun _ k => k.mono fun _ k n m => ⟨k n m, nofun⟩

theorem bounded_iff (f : ∀ i, M i ⟶ M' i) (l : ∀ᶠ i in 𝒰, ∀ n ∈ Finset.Icc 1 N, isoError ((f i).app (n • h i)) ≤ ε) : Bounded N 𝒰 h M ↔ Bounded N 𝒰 h M' := by
  constructor <;> exact fun ⟨m, k⟩ => ⟨m + ε, (k.and l).mono fun i k n m => by linarith [k.1 n m, k.2 n m, abs_le.1 (abs_len_sub_le ((f i).app (n • h i)))]⟩

theorem rank_map (r : Ranks.IsRank 𝒰 (L := fun i => (C i).stage (Z i) (am i)) N σ) (f : ∀ i, M i ⟶ M' i)
    (l : ∀ᶠ i in 𝒰, ∀ n ∈ Finset.Icc 1 N, isoError ((f i).app (n • h i)) ≤ ε) (b : Bounded N 𝒰 h M) : |σ M - σ M'| ≤ N * (N * ε) :=
  r.near f b.isFit_of_bounded ((bounded_iff f l).1 b).isFit_of_bounded (l.mono fun _ k => (Finset.sum_le_card_nsmul _ _ _ k).trans (by simp))

end FormsAsCovers.Summit.Robustness.Inner
