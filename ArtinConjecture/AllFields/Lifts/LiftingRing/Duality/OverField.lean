import ArtinConjecture.AllFields.Lifts.LiftingRing.Duality.FiniteQuotientLimit
import ArtinConjecture.AllFields.GaloisPoints.DualCocycles.TopologicalGenerators
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Models
noncomputable section
open scoped Classical Matrix
namespace ArtinAllFields.GaloisLifts.LiftingRing.DegreeTwoDuality
open ArtinSoluble ArtinSoluble.CA Gal Function
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {A k X Y T ι : Type} [CommRing A] [AddCommGroup X] [Module A X]
  [AddCommGroup Y] [Module A Y] [Fintype ι] [DecidableEq ι] [Field k] [Algebra A k] {ρ : MatRep F.G ι A} {J : Finset F.Prime} {d : Set (ι → A)}

theorem map_act (f : X →ₗ[A] Y) (g x) : f.compLeft ι (ρ.tensor X g x) = ρ.tensor Y g (f.compLeft ι x) := funext (map_matVec f _ _)

variable (S ρ J) in
def IsSelmerCocycle₂ (y : F.G → ι → X) : Prop :=
  IsContCocycle A (ρ.tensor X) (inertiaOff F.G S.set) y ∧ ∀ v ∈ S.primes \ J, ∃ m, ∀ g ∈ Dec v, y g = ρ.tensor X g m - m

theorem IsSelmerCocycle₂.map {y : F.G → ι → X} (h : IsSelmerCocycle₂ S ρ J y) (f : X →ₗ[A] Y) : IsSelmerCocycle₂ S ρ J fun g => f.compLeft ι (y g) :=
  ⟨⟨fun a b => by rw [h.1.mul, map_add, map_act], h.1.cont.map _, fun g hg => by rw [h.1.unr g hg, map_zero]⟩,
    fun v hv => (h.2 v hv).elim fun m e => ⟨f.compLeft ι m, fun g hg => by simp only [e g hg, map_sub, map_act]⟩⟩

variable {P : Submodule A k} {D : Subgroup F.G} {f : F.G → F.G → ι → k}

theorem Bd.map {c u} (h : Bd (ρ.tensor X) c D u) (φ : X →ₗ[A] k) (e : ∀ g ∈ D, ∀ h ∈ D, φ.compLeft ι (c g h) = f g h) :
    Bd (ρ.tensor k) f D fun g => φ.compLeft ι (u g) := ⟨h.1.map _, fun a ha b hb => by rw [← e a ha b hb, h.2 a ha b hb, map_add, map_sub, map_act]⟩

variable [IsCNL A]

variable [IsDomain A] (inj : Injective (algebraMap A k)) (hρ : ρ.IsRep A S.set)
include inj hρ

variable [ResFin p A] [CharP k p]

end ArtinAllFields.GaloisLifts.LiftingRing.DegreeTwoDuality
