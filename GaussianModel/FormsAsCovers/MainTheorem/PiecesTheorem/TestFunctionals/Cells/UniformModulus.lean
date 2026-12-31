import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Depth

set_option backward.isDefEq.respectTransparency false

local notation "Cvx" => Grand.Limit.IsConvex

namespace FormsAsCovers.Summit.Generic
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over Free Finset
open Grand.Limit (Divisors)
open Products.Lat (Divides conv)
open scoped ENNReal

variable {ε C : ℝ} {ω : ℝ → ℝ}

def HasModulus {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} (M : Y.Mod H) (Q a : Deg H) (ω : ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Ioc (0 : ℝ) 1, |dim M a - dim M (a + x • Q)| ≤ ω x ∧ Kernels M a (x • Q) (ω x)

theorem flat_seq_le {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a b : Deg H} (plain : IsPlain M) (L : Flat fun _ => M) {s : _ → Y.Ring} (p : 0 ≤ ε)
    (m : ∀ q, s q ∈ Y.all.sec ↑(b - a)) (v : Cvx (b - a).1) (k : ∀ q, Rk ⊤ (mul M a b (s q)).hom.range ≤ .ofReal ε) : Rk ⊤ (act L a b (Y.seq s)).range ≤ .ofReal ε := by
  simp only [coker_eq (have := plain.space b; show RamanujanBound.elen (M.obj b) ≠ ∞ from Rk_ne_top Module.Finite.fg_top ⊥), ENNReal.ofReal_le_ofReal_iff p] at k
  have := plain.space a
  have l := Free.le_Rk_of_lim L (ρ := dim M b - ε) (W := (act L a b (Y.seq s)).range) (fun q => Submodule.fg_range (mul M a b (s q)).hom)
    (fun y h => by choose x e using h; exact ⟨_, (act_lim L m (Free.seq_mem m v) x).trans (congrArg _ (funext e))⟩) fun x l => .of_forall fun q => l.le.trans (sub_le_comm.1 (k q))
  have e := congrArg ENNReal.toReal (Rk.add_of_le (le_top (a := (act L a b (Y.seq s)).range)) bot_le)
  have fin {U V : Submodule Y.flat.Cᵐᵒᵖ (L.mod.obj b)} : Rk U V ≠ ⊤ := ne_top_of_le_ne_top (Rk_ne_top Module.Finite.fg_top V) (Rk.mono_left le_top)
  rw [ENNReal.toReal_add fin fin] at e
  replace e := e.trans (tendsto_nhds_unique (L.tendsto_dim _) tendsto_const_nhds)
  rw [← ENNReal.ofReal_toReal fin]; exact ENNReal.ofReal_le_ofReal (by linarith)

end FormsAsCovers.Summit.Generic
