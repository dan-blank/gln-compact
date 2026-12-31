import ArtinConjecture.SolubleLayers.TwistPolynomials.RankBound.Algebra
import ArtinConjecture.SolubleLayers.TwistPolynomials.Descent.Lemmas
import ArtinConjecture.SolubleLayers.TwistPolynomials.FieldsChebotarev
import ArtinConjecture.SolubleLayers.TwistPolynomials.Dominance.Unfolding

namespace ArtinSoluble.G.TwistRankBound
open R Charts Ctx PlaceDescent Function

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {C : Ctx D} {L : LimitField p} {ι κ σ K : Type} [Field K]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {χ η : C.UnitValuedFunctions} {w : ι → Place p} {u v : Place p}

theorem ev_slope (a : Finset ι → K) (t s : ι → K) : ev (slope a t) s = (ev a t)⁻¹ * ev a (t + s) := by
  rw [← ev_shift, ev, ev.eq_1 (shift a t)]; simp [slope, Finset.mul_sum, mul_assoc]

theorem slope_part {f : κ → ι} (hf : Injective f) (a : Finset ι → K) {t : ι → K} (ht : ∀ i ∉ Set.range f, t i = 0) :
    slope (part f a) (t ∘ f) = part f (slope a t) := ev_injective fun s => by
  obtain ⟨s, hs, rfl⟩ : ∃ s' : ι → K, (∀ i ∉ Set.range f, s' i = 0) ∧ s' ∘ f = s :=
    ⟨extend f s 0, fun i h => extend_apply' _ _ _ h, extend_comp hf _ _⟩
  rw [ev_part hf _ hs, ev_slope, ev_slope, ev_part hf _ ht, ← ev_part hf a (t := t + s) fun i h => by simp [ht i h, hs i h]]; rfl

theorem part_part (f : κ → ι) (g : σ → κ) (a : Finset ι → K) : part g (part f a) = part (f ∘ g) a := by
  ext; simp [part, Finset.image_image]

theorem line_I (l : Line D v) : v.I ≤ D.K := fun x hx => D.K_fixed x (l.deep.1.toAbsoluteGalois_eq_one_of_mem_inertia hx)

end ArtinSoluble.G.TwistRankBound
