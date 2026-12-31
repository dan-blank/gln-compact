import GaussianModel.Arakelov.Digits.SubbundleCounts
import GaussianModel.Arakelov.Digits.PositiveBundle
import GaussianModel.Arakelov.Digits.LineBundleJets

noncomputable section
namespace Arakelov.Digit
open Finset Filter Topology Matrix RamanujanBound RamanujanBound.Variety
open Fintype (card)
variable {d D E N : ℕ} {L : ℝ}

namespace Setup
variable {k I : Type} [CommRing k] {X : Variety k} [e : Standard X] [base : Base X d] {S : Setup d X} {a b c g : X.G} {n : I → ℕ+}

omit base in
theorem Above.le {m m' t t' : ℕ} (h : Above m t a) (l : m' ≤ m := by omega) (l' : t' ≤ t := by simp) : Above m' t' a := h.mono l l' (by simp)

omit base in
theorem Above.up {m t : ℕ} (h : Above m t a) (p : 0 ≤ e.degree b) : Above m t (a + b) := h.mono le_rfl le_rfl (by rwa [add_sub_cancel_left])

def Count.comp (ν : S.Count) (t : ℕ) (c : X.G) : S.Count :=
  ⟨ν.l, ν.dvd, fun r O => ν.val (r + d) (fun n => ⟨S.near (t * n) (O n).a (O n).K, (n : ℕ) • c⟩) - ν.val (r + d) fun n => ⟨S.near (V := (O n).V) (t * n) (O n).a ⊥, (n : ℕ) • c⟩,
    fun h => congrArg₂ _ (ν.congr (h.mono fun _ e => by rw [e])) (ν.congr (h.mono fun _ e => by rw [e]))⟩

end Setup
end Arakelov.Digit
