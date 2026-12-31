import GaussianModel.Foundations.Flag.Main

noncomputable section
namespace Maass.HardSubspace₂.SeparatingFlags₂.Mixing
open GaussianFoundations GaussianFoundations.Flag MeasureTheory Set
variable {A B : Type*} [Lattice A] [BoundedOrder A] [RankLattice A] [Lattice B] [BoundedOrder B] [RankLattice B]

structure Gentle (T : GaussianFoundations.Flag A → GaussianFoundations.Flag A) : Prop where
  mono : Monotone T
  mean (F) : (T F).mean = F.mean
  shift (F : GaussianFoundations.Flag A) (a) : T (F.shift a) = (T F).shift a

namespace Gentle
variable {T : GaussianFoundations.Flag A → GaussianFoundations.Flag A} (h : Gentle T) (F G : GaussianFoundations.Flag A)
include h

theorem dist_le : dist (T F) (T G) ≤ dist F G := by
  rw [dist_eq_inf, dist_eq_inf, h.mean, h.mean, ← h.mean (F ⊓ G)]; gcongr; exact h.mono.map_inf_le _ _

end Gentle

structure Embeds (f : Map A B) : Prop where
  scales : ∃ c, f.Scales c
  inf (a b) : f (a ⊓ b) = f a ⊓ f b

structure Reflects (g : Map A A) : Prop extends g.IsEmb where
  twice (a) : g (g a) = a

variable {g : Map A A} {g' : Map B B} {f : Map A B} {w : ℝ}

theorem Reflects.embeds (h : Reflects g) : Embeds g := ⟨⟨_, h.scales⟩, h.inf⟩
theorem Reflects.map_map (h : Reflects g) (F : GaussianFoundations.Flag A) : (F.map g).map g = F := by ext; apply h.twice

variable [CompleteSpace A] [CompleteSpace B] (F G : GaussianFoundations.Flag A)

variable (g w) in
def T : GaussianFoundations.Flag A := (F ⊔ ((2⁻¹ : ℝ) • (F + F.map g)).shift (-(w / 2))) ⊓ ((2⁻¹ : ℝ) • (F + F.map g)).shift (w / 2)

variable {σ ι : Type*} {g : σ → Map A A} {g' : σ → Map B B} (l : List σ)

def smooth (g : σ → Map A A) (w : ℝ) (l : List σ) (F : GaussianFoundations.Flag A) : GaussianFoundations.Flag A := l.foldr (fun s => T (g s) w) F

@[simp] theorem smooth_nil : smooth g w [] F = F := rfl
@[simp] theorem smooth_cons (s) : smooth g w (s :: l) F = T (g s) w (smooth g w l F) := rfl

variable (h : ∀ s, Reflects (g s)) (p : 0 ≤ w)
include h p

end Maass.HardSubspace₂.SeparatingFlags₂.Mixing
