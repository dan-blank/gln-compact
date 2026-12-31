import AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.OrbitSums.OrbitSum

namespace AbsoluteGrothendieck.SecondMomentDistributions.LatticeOrbitSums
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]

section Red
variable {ι : Type}

def orb_red (n : ℕ) (x : Lat p ι) : ι → ZMod (p ^ n) := fun i => PadicInt.toZModPow n (x i)

def orb_lift (n : ℕ) (a : ι → ZMod (p ^ n)) : Lat p ι := fun i => (((a i).val : ℕ) : ℤ_[p])

theorem orb_neZero (n : ℕ) : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩

theorem orb_red_lift (n : ℕ) (a : ι → ZMod (p ^ n)) : orb_red p n (orb_lift p n a) = a := by
  have := orb_neZero p n
  funext i
  simp [orb_red, orb_lift]

theorem orb_red_eq_iff (n : ℕ) (x y : Lat p ι) :
    orb_red p n x = orb_red p n y ↔ ∀ i, ‖x i - y i‖ ≤ InvPrimePow₂ p n := by
  simp only [funext_iff, orb_red]
  refine forall_congr' fun i => ?_
  rw [← RingHom.sub_mem_ker_iff, PadicInt.ker_toZModPow]
  exact (PadicInt.norm_le_pow_iff_mem_span_pow _ n).symm

theorem orb_mem_cell_iff (n : ℕ) (a : ι → ZMod (p ^ n)) (x : Lat p ι) :
    x ∈ cell p n (orb_lift p n a) ↔ orb_red p n x = a := by
  conv_rhs => rw [← orb_red_lift p n a]
  rw [orb_red_eq_iff]
  exact Iff.rfl

end Red

end
end AbsoluteGrothendieck.SecondMomentDistributions.LatticeOrbitSums
