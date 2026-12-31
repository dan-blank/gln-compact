import GaussianModel.SteinbergRankThree.GaussPoints.Place.Primes.Defs
import GaussianModel.SteinbergRankThree.GaussPoints.Place.Primes.PureSequences
import GaussianModel.MaassForms.Reduction.Valuation.Main

noncomputable section
namespace SteinbergRankThree.Gauss.Primes.Seq
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers Lin.Sub Maass Maass.Remote Filter Topology
open GaussianFoundations.Motives (RegularPlace)
open Maass.Reduction (Coarse)
open Maass.Reduction.ValuationRanks.Valuations

variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {F : SubField L} {𝒰 : Ultrafilter ℕ} {s d : ℝ}

variable (F) in
def up : (ℕ → Aut F.lin) →* ℕ → Aut L := (mapAut F.incl.toHom).compLeft ℕ

theorem graph_up (g n) : (up F g n).1.graph = F.incl (g n).1.graph := (Hom.map_graph ..).symm

theorem exists_mapAut {τ : Aut L} (m : F.HasMap τ.1) : ∃ g, mapAut F.incl.toHom g = τ := by
  have e {a : L.Map Unit Unit} (m : F.HasMap a) : F.incl.onEnd Unit (F.toLin.onMap a) = a :=
    Lin.Map.graph_injective ((Hom.map_graph ..).symm.trans (by rw [F.toLin.graph_onMap m]; exact F.incl_toLin m))
  have i : Function.Injective (F.incl.onEnd Unit) := fun a b e =>
    Lin.Map.graph_injective (F.incl.eq_iff.1 (by simp only [Hom.map_graph]; exact congrArg _ e))
  have n : F.HasMap τ⁻¹.1 := (autOver F.toClass).inv_mem m
  exact ⟨⟨F.toLin.onMap τ.1, F.toLin.onMap τ⁻¹.1, i (by rw [map_mul, e m, e n]; simp), i (by rw [map_mul, e m, e n]; simp)⟩, Units.ext (e m)⟩

variable [Sheaves L] [Places L] [HasCopies L] {v : L.Place}

theorem exists_pos_up (h : HasScale F v) (p : 0 < s) : ∃ g, Pos v s (up F g) := by
  obtain ⟨τ, k, m⟩ := exists_pos h p
  choose g e using fun n => exists_mapAut (m n)
  exact ⟨g, (funext e : up F g = τ) ▸ k⟩

theorem IsPure.map (r : RegularPlace v) (h : HasScale F v) {g} (k : IsPure v s (up F g)) (φ : Hom F.lin F.lin) (p : 0 < d)
    (e : ∀ (X : F.lin.Sub (Unit ⊕ Unit)) ⦃a⦄, 0 ≤ a → rkAt v (d * a) .snd (F.incl (φ X)) = rkAt v a .snd (F.incl X)) :
    IsPure v (d * s) (up F ((mapAut φ).compLeft ℕ g)) := by
  have eq (g n) {a} (z : 0 ≤ a) : low v a (up F ((mapAut φ).compLeft ℕ g) n) = low v (a / d) (up F g n) := by
    rw [low, low, graph_up, graph_up, ← e _ (div_nonneg z p.le), mul_div_cancel₀ _ p.ne', φ.map_graph]; rfl
  have pos {s g} (k : Pos v s (up F g)) : IsPure v (d * s) (up F ((mapAut φ).compLeft ℕ g)) := Pos.isPure r h
    ⟨mul_pos p k.pos, fun z l => by simpa only [eq _ _ z] using k.lo (div_nonneg z p.le) ((div_lt_iff₀' p).2 l),
      fun l => by simpa only [eq _ _ ((mul_pos p k.pos).trans l).le] using k.hi ((lt_div_iff₀' p).2 l)⟩
  obtain ⟨β, b⟩ := exists_pos_up h (s := |s| + 1) (by positivity)
  have := k.mul h (b.isPure r h)
  rw [← map_mul] at this
  convert (pos (this.pos r h (by linarith [neg_abs_le s]))).mul h (pos b).inv using 1
  exacts [by ring, by simp only [map_mul, mul_inv_cancel_right]]

variable {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} (c : Coarse N v 𝒰) (u : ↑𝒰 ≤ (atTop : Filter ℕ))
include u

variable (r : RegularPlace v) (h : HasScale N.field v)

end SteinbergRankThree.Gauss.Primes.Seq
