import GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThickBoxes.Liouville.IntegralMatrices
import GaussianModel.SteinbergRankThree.Coordinates.Counts.MarkedConditions
import GaussianModel.SteinbergRankThree.Adic.DeepReduction
import GaussianModel.MaassForms.RichFields.Point

noncomputable section

namespace SteinbergRankThree.Coordinates.Many.Thick.Liouville
open Filter Topology GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Motives Maass Maass.Adic NumberField Half
open Fintype (card)

variable {τ : Scale} {𝒱 : Ultrafilter ℕ} {J I : τ → Type} {K : Lin} [Tensor K]

variable (𝒱) in
@[simps sites] def lift (R : Chart J) : Chart fun i : τ.outer 𝒱 => J i.2 := ⟨R.sites, fun i => R.Copy i.2, fun i => R.emb i.2, R.inj⟩

theorem eventually_lift {p : τ → Prop} (h : ∀ᶠ i in τ.𝒰, p i) : ∀ᶠ i : ℕ × τ in (τ.outer 𝒱).𝒰, p i.2 := Scale.eventually_outer.2 (.of_forall fun _ => h)

theorem bounded_lift {k : Type} [NormedField k] {a : ∀ i, Matrix (J i) (I i) k} (h : Bounded a) : Bounded fun i : τ.outer 𝒱 => a i.2 :=
  h.imp fun _ => eventually_lift

def constants {k : Type} [NormedField k] (𝒜 : Adic (τ.outer 𝒱) k K) : Adic τ k K where
  act k := 𝒜.act fun i => k i.2
  act_unit := 𝒜.act_unit
  act_congr R _ _ h k e := 𝒜.act_congr (lift 𝒱 R) (bounded_lift h) (bounded_lift k) (eventually_lift e)
  act_add R _ _ h k := 𝒜.act_add (lift 𝒱 R) (bounded_lift h) (bounded_lift k)
  act_mul R _ _ h k := 𝒜.act_mul (lift 𝒱 R) (bounded_lift h) (bounded_lift k)
  act_tens R R' d _ _ h k := 𝒜.act_tens (lift 𝒱 R) (lift 𝒱 R') d (bounded_lift h) (bounded_lift k)
  perm_act R g _ h := 𝒜.perm_act (lift 𝒱 R) g (bounded_lift h)
  act_null R a h := 𝒜.act_null (lift 𝒱 R) (a := fun i => a i.2) fun C => eventually_lift (h C)

variable [Datum] {L : Lin} [World L] {W : AllFields τ L} [AdicAction (τ.outer 𝒱) K] (𝔇 : Deep W 𝒱 K) {F : Type} [Field F] [NumberField F] {𝕜 : Coef}

def place : Point L K := 𝔇.hat.comp (udiag 𝒱 L).toPoint

variable {𝔇} {j : F →+* Qbar} {g : 𝓞 F →+* 𝕜.field} (e : ∀ x : 𝓞 F, 𝔇.num (j x) = g x) (R : Chart J)
include e

variable [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] {R} (top : (constants (adic K 𝕜)).top R = ⊤)
include top

end SteinbergRankThree.Coordinates.Many.Thick.Liouville
