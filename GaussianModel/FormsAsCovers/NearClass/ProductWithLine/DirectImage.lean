import GaussianModel.FormsAsCovers.NearClass.ProductWithLine.InverseImage
import GaussianModel.FormsAsCovers.NearClass.ProductWithLine.Koszul
import GaussianModel.FormsAsCovers.NearClass.Lift.Cone

noncomputable section

namespace FormsAsCovers.Near.Line
open GaussianFoundations.Laurent QuaternionForms Set Filter RamanujanBound Grand Grand.GradedComplexes Tests Tests.Sec FormsAsCovers.Near.Lift
open Grand.Variety (late emb)
open RamanujanBound.Axes
variable {K L P P' : Type} [OpField K] [Algebra ℚ K] [OpField L] {d d' : ℕ} {T : Tower K d P} {T' : Tower K d' P'} {π : P' → P} (h : T.Hom T' π)
  {H : T.space.Convex} {H' : T'.space.Convex} {σ : T'.Ring →+* L} {S : Set GaussianFoundations.Site}

variable (dom : H.1 ∘ π ∈ Space.under H')

def pullDeg : Space.under H →+ Space.under H' := .mk' (fun g => ⟨g.1 ∘ π, by
  obtain ⟨c, a, b⟩ := g.2
  obtain ⟨e, -, k⟩ := Submodule.smul_mem _ c dom
  exact ⟨e, by convert add_mem k (h.convex a) using 1; ext; simp; ring, by convert add_mem k (h.convex b) using 1; ext; simp⟩⟩) fun _ _ => rfl

def pullNef : (frame T H).nef →+ (frame T' H').nef := ⟨⟨fun g => ⟨pullDeg h dom g, h.convex g.2⟩, rfl⟩, fun _ _ => rfl⟩

def push (N : Source (frame T' H') σ S) (a : (frame T' H').nef) (exact : ∀ g, Acyclic (T.whole.axes H) (σ.comp (h.ring.comp (toFun T H)))
    fun k => (N.sec (g + k • pullNef h dom (frame T H).h) : Set (ℕ → L))) : Source (frame T H) (σ.comp h.ring) S where
  sec g := N.sec (pullNef h dom g + a)
  act_mem {g g' _ ξ} m n := by
    obtain ⟨s, k, rfl⟩ := Filtration.exists_of m
    have := N.act_mem (g' := pullNef h dom g' + a) (Filtration.of_mem _ (h.ring s)) n
    rw [show (frame T' H').val _ = h.ring s from toFun_of (by convert! h.mem_sec k using 2; exact add_sub_add_right_eq_sub ..)] at this
    rwa [show (frame T H).val _ = s from toFun_of k]
  exact g := by simpa only [map_add, map_nsmul, add_right_comm _ a] using! exact (pullNef h dom g + a)
  chi := .mk (fun g => N.chi (pullDeg h dom g + a)) fun b => (N.chi.exists_iterate (pullDeg h dom b)).imp fun n z => funext fun g => by
    simpa only [fwdDiff_iter_eq_sum_shift, map_add, map_nsmul, add_right_comm _ a.1, Pi.zero_apply] using congrFun z (pullDeg h dom g + a)
  generators _ := N.generators _
  rank _ := N.rank _
  seen _ := N.seen _

variable (T H) in
structure Pair (W : P → ℝ) where
  L : Type
  [field : OpField L]
  j : UltraPower K late →ₒ L
  σ : T.Ring →+* L
  thick : IsThick j σ homes
  (M₀ M₁ : Source (frame T H) σ homes)
  le (g) : M₁.sec g ≤ M₀.sec g
  killed {g g' : (frame T H).nef} : g.1.1 + W ≤ g'.1.1 → M₀.sec g ≤ M₁.sec g'

attribute [instance] Pair.field

end FormsAsCovers.Near.Line
