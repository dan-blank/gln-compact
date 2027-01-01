import GaussianModel.Foundations.CategoriesAndStructures.Ideals

noncomputable section
namespace GaussianFoundations.Bridge
open CategoryTheory Limits MonoidalCategory Function Lin.Sub Statement Filter Topology
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Rules C]
  {W W' : C} {ι κ P : Type} [Finite ι] [Finite κ] {L : Lin} [Ranked L]

structure Chart (L : Lin) [Ranked L] (W : C) extends Hom (lin W) L where
  spec : Spectator W
  rk_eq {ι : Type} [Finite ι] (X : SumSubobject W ι) : rk (toFun X) = rnk X

instance : CoeFun (Chart L W) fun _ => ∀ {ι : Type} [Finite ι], SumSubobject W ι → L.Sub ι := ⟨fun φ => @Lax.toFun _ _ φ.toLax⟩
attribute [simp] Chart.rk_eq

variable (τ : Twists C P) {D E : ι → DivisorGroup P} {N M : DivisorGroup P} {X Z B : SumSubobject W ι}

namespace Chart
variable (c : Chart L W)

def ExtendsBySpectator (c' : Chart L W') : Prop :=
  ∃ (S : C) (f : S ⊗ W ⟶ W'), Spectator S ∧ IsIso f ∧ ∀ {ι : Type} [Finite ι] (X : SumSubobject W ι), c' (push f (up S X)) = c X

theorem sat_iff : Sat X B ↔ X ≤ B ∧ ∀ Z ≤ B, c Z ≤ c X → Z ≤ X :=
  ⟨fun s => ⟨s.le, fun Z l h => s.le_of_null l (by rw [← c.rk_eq, ← c.rk_eq, c.map_sup, sup_eq_left.2 h])⟩, fun h => ⟨h.1, fun Z l l' r => by
    rw [l.antisymm (h.2 Z l' (eq_of_le_of_rk_le (c.mono l) (by simp [r])).ge)]⟩⟩

theorem le_of_sat (s : Sat X B) (l : Z ≤ B) (h : c Z ≤ c X) : Z ≤ X := (c.sat_iff.1 s).2 Z l h

theorem sat_inf_ker (c : Chart L W) (s : Sat X B) (f : Mat ι κ) : Sat (X ⊓ ker f) B := c.sat_iff.2 ⟨inf_le_left.trans s.le, fun Z l h => by
  rw [c.map_inf, le_inf_iff] at h
  exact le_inf (c.le_of_sat s l h.1) (map_le_iff.1 (c.le_of_sat (sat_bot c.spec.bundle ⊤) le_top (by rw [c.map_map, map_le_iff, ← c.map_comap]; exact h.2)))⟩

def HasDeg (D : ι → DivisorGroup P) (Y : L.Sub ι) (d : ℝ) : Prop :=
  ∀ᶠ N in atTop, ∃ X, Sat X (amb W τ D N) ∧ c X = Y ∧ d = dgr X + rnk X * dd N

variable {c τ} {c' : Chart L W'} {Y : L.Sub ι} {d d' : ℝ}

theorem HasDeg.unique (h : c.HasDeg τ D Y d) (k : c.HasDeg τ D Y d') : d = d' := by
  obtain ⟨N, ⟨X, s, rfl, rfl⟩, Z, s', e, rfl⟩ := (h.and k).exists
  rw [(c.le_of_sat s s'.le e.le).antisymm (c.le_of_sat s' s.le e.ge)]

theorem HasDeg.mono (h : c.HasDeg τ D Y d) (l : c.ExtendsBySpectator c') : c'.HasDeg τ D Y d := by
  obtain ⟨S, f, sp, _, e⟩ := l
  refine Eventually.mono h fun N ⟨X, s, h, k⟩ => ⟨_, ?_, (e X).trans h, by simp [subobjectRank_up sp c.spec.bundle, degree_up₂ sp c.spec.bundle, k]⟩
  rw [amb, ← push_lat f, ← up_lat]; exact (s.times sp.bundle c.spec.bundle ⊤).push f

end Chart

variable (C L) in
structure Atlas where
  Mem {W : C} : Chart L W → Prop
  directed {W W' : C} {c : Chart L W} {c' : Chart L W'} : Mem c → Mem c' → ∃ (V : C) (d : Chart L V), Mem d ∧ c.ExtendsBySpectator d ∧ c'.ExtendsBySpectator d
  cover {ι : Type} [Finite ι] (Y : L.Sub ι) : ∃ (W : C) (c : Chart L W) (X : SumSubobject W ι), Mem c ∧ c X = Y

namespace Atlas
variable (𝒜 : Atlas C L) {c : Chart L W}

def chartDegree (D : ι → DivisorGroup P) (Y : L.Sub ι) : ℝ := Classical.epsilon fun d => ∃ (W : C) (c : Chart L W), 𝒜.Mem c ∧ c.HasDeg τ D Y d

end Atlas
end GaussianFoundations.Bridge
