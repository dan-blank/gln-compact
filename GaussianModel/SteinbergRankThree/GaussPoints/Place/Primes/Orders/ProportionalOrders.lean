import GaussianModel.SteinbergRankThree.GaussPoints.Place.Primes.Orders.Comparison
import GaussianModel.SteinbergRankThree.ConstantExtension.Twists.Sheaves

noncomputable section
namespace SteinbergRankThree.Gauss.Primes
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Sheaf Lin.Sub Maass Maass.Remote Topology MeasureTheory
open Constants.Twists (fibre_product on_image)
open Set (Ioi univ)

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {v v' : L.Place} {a b a' b' : ℝ} {I I' H H' : L.Sheaf Unit}

theorem tail_mul_mem (h : Sheaf.Apart I H) (v) (p : 0 ≤ a) (q : 0 ≤ b) :
    tail (I * H) v (a + b) ∈ Set.Icc (tail I v a + tail H v b - 1) (tail I v a + tail H v b) := by
  rw [tail.eq_1 (I * H), law_mul h, Measure.conv, map_measureReal_apply (by fun_prop) measurableSet_Ioi, ENNReal.ofReal_add p q]; constructor
  · refine le_trans ?_ (measureReal_mono (s₁ := Ioi (.ofReal a) ×ˢ Ioi (.ofReal b)) fun e m => by exact ENNReal.add_lt_add m.1 m.2)
    rw [measureReal_prod_prod]; change _ ≤ tail I v a * tail H v b
    nlinarith [show tail I v a ≤ 1 from measureReal_le_one, show tail H v b ≤ 1 from measureReal_le_one]
  · refine (measureReal_mono (s₂ := Ioi (.ofReal a) ×ˢ univ ∪ univ ×ˢ Ioi (.ofReal b)) fun e m => by simpa using lt_or_lt_of_add_lt_add m).trans ?_
    exact (measureReal_union_le ..).trans (by simp [tail])

variable (v v') in
structure Matched where
  F : SubField L
  σ : PartialFieldEmb F L
  σ' : PartialFieldEmb F L
  rk_map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X} : F X → rk ((val v (σ X)).map f) = rk ((val v' (σ' X)).map f)

namespace Matched
variable (M : Matched v v')

abbrev symm : Matched v' v := ⟨M.F, M.σ', M.σ, fun f _ m => (M.rk_map f m).symm⟩

def Same (F F' : L.Sheaf ι) : Prop := ∃ (κ : Type) (_ : Finite κ) (X : L.Sub κ) (f : Mat κ ι),
  M.F X ∧ Bdl (M.σ X) ∧ Bdl (M.σ' X) ∧ (sheaf (M.σ X)).map f = F ∧ (sheaf (M.σ' X)).map f = F'

variable {M}

namespace Same
variable {F F' G G' : L.Sheaf ι}

protected theorem top : M.Same (⊤ : L.Sheaf ι) ⊤ := ⟨ι, ‹_›, ⊤, 1, M.F.top, by simp [Bdl.top]⟩

protected theorem map (g : Mat ι κ) : M.Same F F' → M.Same (F.map g) (F'.map g) :=
  fun ⟨_, _, X, f, m, b, b', e, e'⟩ => ⟨_, _, X, g.comp f, m, b, b', by rw [← e, Lin.Sub.map_map], by rw [← e', Lin.Sub.map_map]⟩

theorem fibre (g : Mat ι κ) {G G'} : M.Same F F' → M.Same G G' → M.Same (F ⊓ comap g G) (F' ⊓ comap g G') := by
  rintro ⟨_, _, X, f, m, x, x', rfl, rfl⟩ ⟨_, _, Y, f', n, y, y', rfl, rfl⟩
  have e (j : PartialFieldEmb M.F L) (k : Mat _ κ) : j (X.prod Y ⊓ ker k) = (j X).prod (j Y) ⊓ ker k := by
    rw [j.map_inf (by in_class) (by in_class), j.map_prod m n, j.map_comap _ M.F.bot, j.map_bot]
  refine ⟨_, inferInstance, X.prod Y ⊓ ker (f'.comp .snd - (g.comp f).comp .fst), f.comp .fst, by in_class, ?_⟩
  rw [e, e]; exact ⟨by in_class, by in_class, fibre_product x y .., fibre_product x' y' ..⟩

protected theorem comap (g : Mat κ ι) (h : M.Same F F') : M.Same (F.comap g) (F'.comap g) := by simpa using Same.top.fibre g h

end Same

end Matched
end SteinbergRankThree.Gauss.Primes
