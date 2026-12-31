import ArtinConjecture.SolubleLayers.BoundaryPoints.Torus
import ArtinConjecture.SolubleLayers.BoundaryPoints.Tame
noncomputable section
namespace ArtinSoluble.D
open Lines Matrix Filter
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {D : Fields p} {Y : Data D} {L L' : D.TotallyRealLayer} {J B B' W : Finset (Marked p)} {q : Marked p}

namespace Torus
variable {𝒯 𝒯' 𝒯'' : Torus Y L}

def first {k k' : ℕ} (h : k ≤ k') : Multiplicative (Fin k' → ℤ_[p]) →ₜ* Multiplicative (Fin k → ℤ_[p]) :=
  ⟨.mk' (fun g => .ofAdd fun i => g.toAdd (Fin.castLE h i)) fun _ _ => rfl,
    continuous_ofAdd.comp (continuous_pi fun _ => (continuous_apply _).comp continuous_toAdd)⟩

theorem IsTorusEnlargement.π (h : 𝒯.IsTorusEnlargement 𝒯') (g) : first h.k (𝒯'.π g) = 𝒯.π g :=
  congrArg Multiplicative.ofAdd (funext fun i => congrFun (h.l i) g)

theorem IsTorusEnlargement.twist (h : 𝒯.IsTorusEnlargement 𝒯') (ξ : P.Chars p _) : 𝒯'.twist (ξ.comp (first h.k)) = 𝒯.twist ξ :=
  congrArg (L.half zq * ·) (MonoidHom.ext fun g => congrArg ξ (h.π g))

theorem IsTorusEnlargement.refl (𝒯 : Torus Y L) : 𝒯.IsTorusEnlargement 𝒯 := ⟨subset_rfl, le_rfl, fun _ => rfl, fun i h => (h.not_gt i.2).elim, rfl, rfl⟩

theorem IsTorusEnlargement.trans (h : 𝒯.IsTorusEnlargement 𝒯') (k : 𝒯'.IsTorusEnlargement 𝒯'') : 𝒯.IsTorusEnlargement 𝒯'' := by
  refine ⟨h.S.trans k.S, h.k.trans k.k, fun i => (k.l _).trans (h.l i), fun i hi => ?_, by rw [k.ell, h.ell]; rfl, k.σ.trans h.σ⟩
  rcases le_or_gt 𝒯'.k i with a | a
  · exact k.tame i a
  · have := Tame.mono k.S (h.tame ⟨i, a⟩ hi)
    rwa [← k.l] at this

theorem TorusEnlargement.le (h : 𝒯.TorusEnlargement 𝒯') : 𝒯.IsTorusEnlargement 𝒯' := by
  induction h with
  | refl => exact .refl _
  | tail _ a b => exact b.trans a.1

theorem TorusEnlargement.refl (𝒯 : Torus Y L) : 𝒯.TorusEnlargement 𝒯 := Relation.ReflTransGen.refl
theorem TorusEnlargement.trans (h : 𝒯.TorusEnlargement 𝒯') (k : 𝒯'.TorusEnlargement 𝒯'') : 𝒯.TorusEnlargement 𝒯'' := Relation.ReflTransGen.trans h k

theorem Full.mono (h : 𝒯.Full) (k : 𝒯.S ⊆ 𝒯'.S) : 𝒯'.Full := fun J hJ => (h J hJ).imp fun _ a => a.mono subset_rfl k

variable (𝒯)

end Torus
end ArtinSoluble.D
