import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Constants.UncountableExchange
import GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.Main

noncomputable section

namespace FormsAsCovers.Summit.Near

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over Matrix Set
open Prime.Lift (Swaps)
open scoped Cardinal

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex}

theorem EvenSiteBaseChange.exists_conversion (𝕋 : EvenSiteBaseChange Y) (big : X.IsBig H) {L : Type} [OpField L] (T : Y.C →+* L) (f : L →ₒ 𝕋.base.C) (e : f.toRingHom.comp T = 𝕋.T) :
    ∃ c : Conversion H T, c.Y' = 𝕋.base.flat := by
  have same {α β : Type} (B : Matrix α β Y.C) : (B.map T).map f.toRingHom = B.map 𝕋.T := e ▸ rfl
  let κ : 𝕋.base.C →+* 𝕋.base.flat.C := (MulSemiringAction.toRingHom 𝔖 _ regroup).comp (mk₃.comp (Pi.constRingHom ..))
  refine ⟨{
    Y' := 𝕋.base.flat
    change := (((Change.ultra Y.K Y.F late).trans (.ultra _ _ late)).trans 𝕋.change).trans (.ultra _ _ late)
    change_eq s := congrArg (UltraPower.diag late) (𝕋.embed s)
    κ := κ.comp f.toRingHom
    odd o := lies_regroup ((((UltraPower.diag late).comp (twice _)).comp f).lies_iff.2 o)
    R A := 𝕋.matrices A big
    unit A _ _ _ _ l := by rw [RingHom.comp_assoc, e]; exact congrArg (Matrix.map · _) (𝕋.action_unit A big l)
    one A _ _ l := by rw [RingHom.comp_assoc, e]; exact congrArg (Matrix.map · _) (𝕋.action_one A big l)
    const A a c := by
      rw [matrices, Matrices.map_act, Matrices.map_act, action_const, 𝕋.action_one A big le_rfl]
      exact Matrix.ext fun _ _ => (smul_mul' ..).trans (congrArg (· * _) (regroup_smul _).1)
    regular A := 𝕋.isRegular A big
    map A B t u o h a b s m := (Matrix.map_mul (f := MulSemiringAction.toRingHom 𝔖 _ regroup)).symm.trans ((congrArg (Matrix.map · _)
      (action_map A big B (u := fun a => (u a).map f.toRingHom) (fun a i j => f.lies_iff.2 (o a i j))
        (fun m => by simpa only [Matrix.map_mul, same] using! congrArg (Matrix.map · f.toRingHom) (h m)) m)).trans Matrix.map_mul)
    piece A m W o h := (𝕋.isPiece A big (W := fun a => (W a).map f.toRingHom) (by rw [mat, ← e]; exact h.map f.toRingHom)
      fun a i j => f.lies_iff.2 (o a i j)).map (MulSemiringAction.toRingHom 𝔖 _ regroup)
    kernels A _ _ _ _ reg := 𝕋.kernels A big reg }, rfl⟩

end FormsAsCovers.Summit.Near
