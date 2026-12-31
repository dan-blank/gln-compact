import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SupportLemma.Support
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.WholeGroup.WeightOne

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def cyclotomicLevelKer (n : ℕ) : Subgroup (padicInertiaSubgroup p) :=
  ((Units.map (PadicInt.toZModPow (p := p) n).toMonoidHom).comp (inertiaCyclotomicChar p)).ker

theorem cyclotomicLevelKer_open (n : ℕ) : IsOpen (cyclotomicLevelKer p n : Set (padicInertiaSubgroup p)) := by
  have hlc : IsLocallyConstant fun σ : padicInertiaSubgroup p =>
      PadicInt.toZModPow n ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) :=
    (isLocallyConstant_fun_toZModPow p n).comp_continuous (inertiaCyclotomicChar_cont (p := p))
  have : (cyclotomicLevelKer p n : Set (padicInertiaSubgroup p)) =
      (fun σ : padicInertiaSubgroup p => PadicInt.toZModPow n ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p])) ⁻¹' {1} := by
    ext σ
    simp only [cyclotomicLevelKer, SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.comp_apply,
      Set.mem_preimage, Set.mem_singleton_iff, Units.ext_iff, Units.coe_map, Units.val_one]
    rfl
  rw [this]
  exact hlc.isOpen_fiber 1

theorem smul_root_eq_of_mem_cyclotomicLevelKer (n : ℕ) (σ : padicInertiaSubgroup p) (hσ : σ ∈ cyclotomicLevelKer p (n + 1)) (ζ : ℂ_[p])
    (hζ : ζ ^ (p ^ (n + 1)) = 1) : σ • ζ = ζ := by
  have h1 : PadicInt.toZModPow (n + 1) ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
    have := congrArg (fun u : (ZMod (p ^ (n + 1)))ˣ => (u : ZMod (p ^ (n + 1)))) hσ
    simpa using this
  have hlt : 1 < p ^ (n + 1) := Nat.one_lt_pow (Nat.succ_ne_zero n) (Fact.out : p.Prime).one_lt
  have : Fact (1 < p ^ (n + 1)) := ⟨hlt⟩
  rw [inertiaCyclotomicChar_cyc (n + 1) ζ hζ σ, h1, ZMod.val_one, pow_one]

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
