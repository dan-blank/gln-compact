import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.AlmostIsomorphicModules
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.GroundSectionSubstitution
import GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.NearlyFixed

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.StrongRankDescent

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Set Robustness.Link Summit.Model Summit.Model.Over
open Diagonal.PartialClassEmbedding (groundFn ground_mem fn_ground)
open Weak (termwise termwise_mem spread_mem)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {𝕋 : Summit.Near.EvenSiteBaseChange Y} {H : (convex P).Convex}

local notation "root" => Diagonal.PartialClassEmbedding.ground

variable (X) in
noncomputable abbrev onLines : Proper X.self X.line.self Prod.fst := .ground (ρ := Prod.fst) X.toLine _

theorem twins_spread_ev_termwise [Fact (X.IsBig H)] {a b : Deg H} {s} (m : s ∈ Y.all.sec ↑(b - a)) : ActsAsWideSection a b 𝕋 (Weak.spread (Robustness.Compare.extend 𝕋) s) (ev (termwise Y s)) :=
  ⟨spread_mem _ Robustness.Compare.extend_eq m, Weak.ev_mem_wide (termwise_mem m), fun A => Robustness.Compare.act_spread A m⟩

structure Wheel (T : ShiftRepresentation 𝕋.base.flat) where
  old : ShiftRepresentation Y
  ring : X.line.self.Ring →+* Y.flat.Fn
  part : Y.K →+* Y.flat.Fn
  part_mem (c) : part c ∈ Y.wideSec 0
  share {H : (convex P).Convex} [Fact (X.IsBig H.1)] (a : Deg H) (A) : ActsAsWideSection a a 𝕋 (𝕋.base.flat.const (oddConst _ (T.cut A))) (part (old.cut A))
  twin {H : (convex P).Convex} [Fact (X.IsBig H.1)] {a b : Deg H} {D s} : s ∈ X.line.self.all.sec D → (D ⟨·, 0⟩) = (b - a).1 →
    ∃ t, ActsAsWideSection a b 𝕋 t (ring s) ∧ 𝕋.base.flat.fn t = T.fn (𝕋.base.flat.line.fn (root _ s))
  moves {D s w} (L) : s ∈ X.line.self.all.sec D → HasSlopes D w → ∀ v, part (old.cut (arc L (v + w))) * ring s * part (old.cut (arc L v)) = ring s * part (old.cut (arc L v))
  raise (s) : ring ((onLines X).ring s) = ev (ev (Y.flat.fn (root Y.flat s)))
  commute (c) (f : Y.flat.Fn) : Commute (ev (ev f)) (part c)

section

variable {Z : X.Over} (c : Summit.Change Y.K Y.F Z.K Z.F)

noncomputable def twice : Y.Fn →ₒ Z.Fn := UltraPower.map late (UltraPower.map late c.hom)

theorem fn_spread (s) : Z.fn (Weak.spread c s) = twice c (Y.fn s) := (UltraPower.map_mk ..).symm

theorem spread_odd (k) : Weak.spread c (Y.const (oddConst Y k)) = Z.const (oddConst Z (c.j k)) := funext fun _ => by
  change UltraPower.map late c.hom (emb (UltraPower Y.K late) _ (.mk late fun _ => od k)) = emb (UltraPower Z.K late) (UltraPower Z.F late) (.mk late fun _ => od (c.j k))
  simp only [emb_mk, UltraPower.map_mk, c.const, map_oddEmbedding c.j]

theorem twice_ground (e : ∀ s, c.hom (Y.change.hom s) = Z.change.hom s) : ∀ f, twice c (groundFn Y f) = groundFn Z f :=
  Robustness.Link.mk₂_surjective.forall.2 fun _ => by simp only [twice, groundFn, mk₂_apply, UltraPower.map_mk, e]

end

theorem root_line (s) : root Y.line ((onLines X).ring s) = fun n => UltraPower.map late (emb Y.F (Line.rational Y.K Y.F ℚ).G) (root Y s n) := funext fun n => by
  obtain ⟨a, e⟩ := UltraPower.mk_surjective late (s n)
  change UltraPower.map _ _ (UltraPower.map _ _ (UltraPower.map _ _ (s n))) = UltraPower.map _ _ (UltraPower.map _ _ (s n))
  simp only [← e, UltraPower.map_mk]
  exact congrArg _ (funext fun k => (Line.rational X.k X.F ℚ).lift_hom_emb _ Y.change (a k))

end FormsAsCovers.Summit.Prime.StrongRankDescent
