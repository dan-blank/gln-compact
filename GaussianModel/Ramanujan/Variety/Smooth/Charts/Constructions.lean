import GaussianModel.Ramanujan.Variety.Smooth.Charts.Primes

noncomputable section
namespace RamanujanBound.Variety
open TensorProduct Function
variable {k k' : Type} [CommRing k] [CommRing k'] {X Y : Variety k} (s : X.Form) (t : Y.Form) {a : X.A} {n : ℕ}

theorem Map.ker_onChart {Y : Variety k'} (f : Map Y X) : RingHom.ker (f.onChart s) = s.chartIdeal (RingHom.ker f.ring) := Ideal.ext fun z => by
  obtain ⟨n, a, ha, rfl⟩ := s.exists_frac z
  rw [RingHom.mem_ker, f.onChart_frac s ha, s.frac_mem_chartIdeal ha, Form.frac_eq_zero _ (by simpa using f.map_mem ha)]
  simp

namespace Form

instance [IsReduced X.A] : IsReduced s.Chart := isReduced_of_injective s.Chart.val Subtype.val_injective

theorem onChart_cut_surjective (J : Ideal X.A) [X.Homog J] : Surjective ((X.cutMap J).onChart s) := fun z => by
  obtain ⟨n, _, ⟨a, ha, rfl⟩, rfl⟩ := exists_frac _ z
  exact ⟨_, (X.cutMap J).onChart_frac s ha⟩

def cutChart (J : Ideal X.A) [X.Homog J] : (s.Chart ⧸ s.chartIdeal J) ≃ₐ[k] ((X.cutMap J).form s).Chart :=
  (Ideal.quotientEquivAlgOfEq k (((X.cutMap J).ker_onChart s).trans (congrArg _ Ideal.mk_ker)).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := (X.cutMap J).chartAlg s ⟨1, by simp⟩) (s.onChart_cut_surjective J))

@[simp] theorem cutChart_mk (J : Ideal X.A) [X.Homog J] (z : s.Chart) : s.cutChart J (Ideal.Quotient.mk _ z) = (X.cutMap J).onChart s z := rfl

@[simps] def outer : (X.prod Y).Form := ⟨(s.deg, t.deg), s.val ⊗ₜ t.val, Submodule.apply_mem_map₂ _ s.mem t.mem⟩

theorem fst_mul_snd (a : X.A) (b : Y.A) : (X.fst Y).ring a * (X.snd Y).ring b = a ⊗ₜ b :=
  show a ⊗ₜ[k] 1 * 1 ⊗ₜ[k] b = a ⊗ₜ[k] b by simp

theorem outer_mem_irr (hs : s.val ∈ X.irr) (ht : t.val ∈ Y.irr) : (s.outer t).val ∈ (X.prod Y).irr :=
  Set.mem_of_eq_of_mem (fst_mul_snd s.val t.val).symm (Ideal.mul_mem_mul (Ideal.mem_map_of_mem (X.fst Y).ring hs) (Ideal.mem_map_of_mem (X.snd Y).ring ht))

variable {s t} in
theorem IsChart.outer (hs : s.IsChart) (ht : t.IsChart) : (s.outer t).IsChart := by
  refine ⟨s.outer_mem_irr t hs.mem_irr ht.mem_irr, fun g => ?_⟩
  obtain ⟨⟨n, a, ha, m, d⟩, n', a', ha', m', d'⟩ := And.intro (hs.unit g.1) (ht.unit g.2)
  obtain ⟨c, e⟩ : a * s.val ^ n' ∣ s.val ^ (m + n' + (m' + n)) := by rw [pow_add, pow_add]; exact (mul_dvd_mul_right d _).mul_right _
  obtain ⟨c', e'⟩ : a' * t.val ^ n ∣ t.val ^ (m + n' + (m' + n)) := by rw [pow_add, pow_add _ m']; exact (mul_dvd_mul_right d' _).mul_left _
  have := X.mul_mem (l := g.1 + (n + n') • s.deg) ha (X.pow_mem s.mem n') (by module)
  refine ⟨n + n', _, Submodule.apply_mem_map₂ _ this (Y.mul_mem (l := g.2 + (n + n') • t.deg) ha' (Y.pow_mem t.mem n) (by module)), m + n' + (m' + n), c ⊗ₜ c', ?_⟩
  change (s.val ⊗ₜ[k] t.val) ^ _ = (a * s.val ^ n') ⊗ₜ[k] (a' * t.val ^ n) * c ⊗ₜ[k] c'
  simp [e, e']

variable (k) {σ : Type} [Finite σ] (i : σ)

@[simps] def ofVariable : (space k σ).Form := ⟨(1 : ℤ), .X i, MvPolynomial.isWeightedHomogeneous_X ..⟩

end Form
end RamanujanBound.Variety
