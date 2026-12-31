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

variable (k) {σ : Type} [Finite σ] (i : σ)

@[simps] def ofVariable : (space k σ).Form := ⟨(1 : ℤ), .X i, MvPolynomial.isWeightedHomogeneous_X ..⟩

end Form
end RamanujanBound.Variety
