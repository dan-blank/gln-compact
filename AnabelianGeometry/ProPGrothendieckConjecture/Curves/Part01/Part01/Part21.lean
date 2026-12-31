import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part22

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter Multiplicative ProPGrothendieck.CurveTowers.F
variable {p : ℕ} [Fact p.Prime] {Y : Su p} {r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q) {G : Type} [AddCommGroup G] {ρ : Y.Q → G} {F : Y.Q → G → ℤ_[p]} {n : ℤ_[p]}
variable (ρ F) in
def K1e (H : AddSubgroup G) : Prop := (∀ g h x, F (g * h) x = F g x + F h (x - ρ g)) ∧ (∀ x, Continuous (F · x)) ∧ (∀ g x, ∀ z ∈ H, F g (x + z) = F g x) ∧ ∀ (i : Fin r) x, F (S.c i.succ (ofAdd 1)) x = 0
variable {H : AddSubgroup G}
variable {S} (f : K1e S ρ F H)
include f
omit f
end ProPGrothendieck.CurveTowers.A.P
