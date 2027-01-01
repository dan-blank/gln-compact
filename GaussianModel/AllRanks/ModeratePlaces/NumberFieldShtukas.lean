import GaussianModel.AllRanks.ModeratePlaces.Main
import GaussianModel.AllRanks.Values.Rank.Main
import GaussianModel.AllRanks.ShtukaField.ReflectionExchange
import GaussianModel.AllRanks.ShtukaField.Cone.CoverDegree
import GaussianModel.AllRanks.Chain.Structure
import GaussianModel.AllRanks.RestrictionOfScalars.Adeles
import GaussianModel.AllRanks.VarietyProperties.PolytopeFibres
import GaussianModel.AllRanks.VarietyProperties.Lattices
import GaussianModel.AllRanks.VarietyProperties.ModeratePlaces
import GaussianModel.AllRanks.VarietyProperties.ShtukaCover

noncomputable section

namespace Grand

open GaussianFoundations Maass Filter Topology 𝔸

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n]

namespace Sht

variable {I : Type*} {l : Filter I} {u u' : I → InvertibleMatrixClass (Sht (matrices L) n)} {φ ψ : Exponent n}

def IsUnitOf (l : Filter I) (u : I → InvertibleMatrixClass (Sht (matrices L) n)) (φ : Exponent n) : Prop := ∀ ⦃s : Sight n _⦄, s.IsFar → s.Agrees l u φ

namespace IsUnitOf

protected theorem one : IsUnitOf (L := L) (n := n) l (fun _ => 1) 0 := fun _ _ => .one

variable (h : IsUnitOf l u φ)
include h

protected theorem mul (k : IsUnitOf l u' ψ) : IsUnitOf l (fun i => u i * u' i) (φ + ψ) := fun _ f => (h f).mul (k f)

protected theorem inv : IsUnitOf l (fun i => (u i)⁻¹) (-φ) := fun _ f => (h f).inv

protected theorem flow (ξ : ℝ) : IsUnitOf l (fun i => InvertibleMatrixClass.emb (flow _ n ξ) (u i)) (ξ.exp • φ) := fun _ f => (Sight.agrees_comp.1 (h (f.flow ξ)) :)

protected theorem act {g} (m : g ∈ linearGL n) : IsUnitOf l (fun i => InvertibleMatrixClass.emb (act _ g) (u i)) (g • φ) := fun _ f =>
  (Sight.agrees_comp.1 (h (f.act ⟨g, m⟩)) :)

variable [NeZero n]

end IsUnitOf

variable (L n) in
theorem exists_units [NeZero n] : ∃ l : Filter (Exponent n → InvertibleMatrixClass (Sht (matrices L) n)), l.NeBot ∧ ∀ φ, IsUnitOf l (· φ) φ :=
  (HasFarUnits.out (W := matrices L) (n := n)).exists_filter.imp fun _ h => ⟨h.1, fun φ s f => h.2 s f φ⟩

end Sht

namespace Setting

open Place

variable [NeZero n] (𝓖 : Setting L n)

theorem signed : (Place.numbers 𝓖).Signed :=
  Sign.signed (fieldRank_pos n) (hasPowers_numbers 𝓖 𝓖.hasPowers) (Sign.isSteady_of_seesChains (seesChains (Value.hasChains 𝓖)))

@[simps numbers] def shtukas (two : 2 ≤ frank n) : Shtukas n where
  numbers := Place.numbers 𝓖
  signed := 𝓖.signed
  places := seesChains (Value.hasChains 𝓖)
  act := numbers_act 𝓖 two
  exceptional := by
    obtain ⟨H, C, e, inj⟩ := exists_small (matrices L) n
    obtain ⟨X⟩ := H.nonempty_farChains e inj
    obtain ⟨𝓗, mem⟩ := Setting.exists_large two {.second H}
    obtain ⟨j, χ, mass, edge⟩ := 𝓗.leg
    obtain ⟨c, -, e⟩ := Setting.num_eq_smul two 𝓗 𝓖
    refine (seesChain (Value.hasChains 𝓗) X X.fixed (Finset.singleton_subset_iff.1 mem) mass edge).imp fun k h φ s => ?_
    obtain ⟨x, m, fixed, major, tube, sees⟩ := h φ s
    refine ⟨x, m, fixed, major, tube, fun E D p a near lim => sees E D p a near fun Z b Δ z q r => ?_⟩
    simpa only [Place.numbers, Numbers.comap_num, e, LinearMap.smul_apply, smul_eq_mul, mul_zero] using (lim Z b Δ z q r).const_mul c

end Setting

end Grand
