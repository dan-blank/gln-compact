import GaussianModel.SteinbergRankThree.Line.Box.Defs
import GaussianModel.MaassForms.TwoLegs.Flow.Congruence
import GaussianModel.MaassForms.TwoLegs.Covers.LargeCovers
import GaussianModel.MaassForms.TwoLegs.ExactSolutions.Main

noncomputable section
namespace SteinbergRankThree.Line.Flowing
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Maass Maass.Legs Maass.Legs.Flowing Maass.Legs.Box Finset Filter Topology MeasureTheory Reduction
open GaussianFoundations.Ideles (Place pnorm flow)
open Maass.Legs.Square (selecting measurableSet_selecting hecke_weight eventually_union)
open Motives.Fields (IsFrob isFrob_pnorm)
open scoped Classical

variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] (𝓦 : Wide τ F L) (u : Dial L) {X : Marked F L} {ε : ℝ}

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (Z : Flow)

def classes {div : Place F → L.Div} (h : Factors D div) : Classes D Z where
  given := ⋃ 𝔭, selecting D div 𝔭
  cls x := Z.real (Real.log x.1)
  measurableSet := have := countable_place (F := F); .iUnion measurableSet_selecting
  measurable := (Measurable.of_discrete (f := fun p : Nat.Primes => Z.real (Real.log p))).comp measurable_fst
  pos_cls _ := Z.pos_real _
  length := 2 * 1
  heavy := (hecke_weight h one_pos).imp fun c => And.imp_right fun w => by
    obtain ⟨t, -, w⟩ := (atTop_basis.comap _).eventually_iff.1 w
    filter_upwards [eventually_ge_atTop t] with P l
    have := @w ((flow F).real (P + 1)) (by simp; linarith)
    rw [Flow.pos_real, add_sub_cancel_right] at this
    exact this.trans (measure_mono fun x ⟨𝔭, o, _⟩ => Set.mem_iUnion.2 ⟨𝔭, o⟩)

end SteinbergRankThree.Line.Flowing
