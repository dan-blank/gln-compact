import GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Rank.GenericLengths
import GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Rank.SpanApproximation

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand Grand.Variety Filter Topology Products Products.Rough Prime.Yoneda
open Grand.Limit (Divisors IsConvex)
open Free (act)
open NearSectionPair (Preserves push pushMat)
open Model.Over (Flat steady_mem)
open FormsAsCovers.Summit.Prime (many)

variable {P F Ω C ι κ : Type} [OpField F] [OpField Ω] [OpField C] [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {J : Site ↪ Site}
  {a b h o : Deg H} {r ε δ : ℝ} {n t : ℕ} {E : Y.Sheaf H} {L : Flat fun _ => E.M} [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {φ : F →ₒ Ω} {W : Plane S φ T.reserved}
  {B : Prime.Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A} {k : Deg H → ℕ} {R : ∀ a : Deg H, IsConvex a.1 → N.Row L (a + o) (k a)} {j : C →+* Up W.E} {U : Set Site}
  {V V' : GradedSubmodules (moved (J.trans T.free) L)} {Z Z' : Sites.Sub W R j} (c : IsConvex h.1)

instance : Preorder (Sites.Sub W R j) := .lift fun Z (a : {a : Deg H // IsConvex a.1}) => Z.row a.2

variable (J T L) in
def torsion : GradedSubmodules (moved (J.trans T.free) L) := subs (T.generic ⊥) fun _ _ _ m => (preserves_torsion (steady_mem (mover_mem _ m))).2 rfl

theorem fresh_left (count : U.Countable) (off : .range J ⊆ Uᶜ) {s} (m : s ∈ Y.all.sec ↑(b - a)) : (T.room count).Fresh a b (QuaternionForms.move T.free fun _ => mover Y J s) :=
  ⟨(exists_move_eq T.free fun _ => mover Y J s).elim fun g e => e ▸ fun _ => Y.hasSwaps.copy g (mover_mem J m),
    (compl_compl (T.free '' Uᶜ)).symm ▸ lies_move T.free (((lies_mover J s).mono off).of fun _ e => funext fun _ => e), left_trans (Y := Y) s ▸ steady_mem (mover_mem _ m)⟩

variable (V Z n ε) in
def Shows : Prop := ∀ t ∈ Finset.Icc 1 n, W.Nears (fun _ => (R _ (many c t)).1.1) (Sites.family T L (t • h) o V.1) (Z.row (many c t)) ε

variable (Z) in
def _root_.FormsAsCovers.Summit.Prime.Yoneda.Sites.Sub.scalarKoszulHomology (y : Fin (d + 1) → Subring.center Y.Ring) (t : ℕ) : ℝ := letI p (A : Finset (Fin (d + 1))) := many c (t + A.card)
  ∑ A, mass (Z.row (p A)) - 2 * mass (Finset.univ.sup fun A => (Z.row (p A)).map (Mx.lin (W.lift (NearSectionPair.Room.column (R _ (p A)).1 (fun B => (R _ (p B)).1)
    fun B => QuaternionForms.move T.free fun _ => (Koszul.coef y B A).1))))

theorem family_sup : Sites.family T L a o (V ⊔ V').1 = Sites.family T L a o V.1 ⊔ Sites.family T L a o V'.1 :=
  funext fun _ => Prime.comap_unit_sup ..

theorem mass_family (N : Submodule Y.flat.Cᵐᵒᵖ (L.mod.obj a)) : mass (N.comap (.proj () : (Unit → L.mod.obj a) →ₗ[_] _)) = dm N :=
  (length_map_of_injective (f := .proj ()) (fun _ _ e => funext fun _ => e) _).symm.trans (congrArg dm (Submodule.map_comap_eq_of_surjective (fun x => ⟨fun _ => x, rfl⟩) N))

variable {c}

theorem Shows.mono (x : Shows ε n V Z c) (l : ε ≤ δ) : Shows δ n V Z c := (x · · |>.mono l)

theorem Shows.sup (x : Shows ε n V Z c) (y : Shows δ n V' Z' c) (l : Z' ≤ Z) : Shows (ε + δ) n (V ⊔ V') Z c := fun t m => by
  rw [family_sup, ← sup_eq_left.2 (show Z'.row (many c t) ≤ Z.row (many c t) from l ⟨_, many c t⟩)]; exact (x t m).sup (y t m)

theorem nears_torsion (fit : IsFit L T) (start : IsConvex o.1) {η} (η0 : 0 < η) :
    W.Nears (fun _ => (R _ (many c t)).1.1) (Sites.family T L (t • h) o (torsion J L T).1) ⊥ η := ⟨_, _, .bot, by simp [Prime.Yoneda.Close, xs, η0.le],
    (((tendsto_add_atTop_nat 1).eventually (le_square (fit.null (a := t • h + o) (Divisors.add_mem (many c t) start)).diag (div_pos η0 four_pos))).and (eventually_ge_atTop 1)).mono
      fun n ⟨l, _⟩ => ⟨(mass_family _).trans_le (le_trans (by rw [Nat.cast_succ]; rfl) (l.trans (by grw [show n + 1 ≤ 2 * n by omega]; push_cast; linarith only))), by simp [xs]; positivity⟩⟩

variable (holds : Sites.Holds W R j) (pencils : W.HasPencils) (ample : ∀ b : Deg H, IsConvex b.1 → T.Ample L (b + o))
include pencils ample

theorem exists_grows [Fintype κ] [DecidableEq κ] {b : κ → Deg H} (p : ∀ i, IsConvex (b i).1) (𝒪 : Order Y.C F) {M} (kept : T.IsKept L (b · + o) M) : ∃ r, Grows (mass <| M ·) r := by
  choose l frame using fun i => (by simpa using (ample _ (p i)).exists_sited 𝒪 le_rfl : ∃ l, Nonempty (T.Sited L 𝒪 (b i + o) l))
  have size (i) := (ample _ (p i)).self.tendsto_dim (frame i).some.1; have spans := pencils.spans fun i => ample _ (p i)
  obtain ⟨r, t, -⟩ := spans.exists_rate kept
  exact ⟨_, spans.grows_of size kept ((Tendsto.sub (f := fun n : ℕ => T.total L (b · + o) (n, n) / n ^ 2)
    ((tendsto_finsetSum .univ fun i _ => size i).congr fun n => by
      rw [← Finset.sum_div, NearSectionPair.total, ← Submodule.pi_top .univ, mass_pi]; exact congrArg (· / _) (Finset.sum_congr rfl fun _ _ => (dm_top_moved_eq_dim (.refl _) L _).symm)) t.diag).congr
        fun n => by rw [← sub_div, sub_sub_cancel])⟩

omit pencils ample in
theorem keeps_scalar {z : Subring.center Y.Ring} (m : z.1 ∈ Y.all.sec ↑(b - a)) {x} (k : x ∈ V.1 a) : act L a b (Y.steady z) x ∈ V.1 b := by
  have : ((moved _ L).act a b (Y.all.of (b - a) z)).hom x ∈ V.1 b := GradedSubmodules.act_mem V k ..
  obtain ⟨γ, e⟩ := exists_mover (J.trans T.free) z.1
  rwa [moved_act _ L m (by abel), left, RingHom.comp_apply, e, smul_center γ z] at this

variable (V) in
theorem exists_hasRate (𝒪 : Order Y.C F) (p : IsConvex b.1) : ∃ r, HasRate (b + o) r T V := by
  exact .imp (fun _ k => Tendsto.congr (fun _ => congrArg (· / _) (mass_family _)) k) <| exists_grows pencils ample (fun _ : Unit => p) 𝒪 (M := fun v => (V.1 (b + o + T.deg v)).comap (.proj ()))
    (by rintro v w z m _ ⟨x, k, rfl⟩; rw [Submodule.mem_comap, LinearMap.proj_apply, NearSectionPair.on_scalar]; exact keeps_scalar (by simpa using m) k)

include holds

theorem HasRate.abs_le {X} (g : HasRate (b + o) r T V) (p : IsConvex b.1) (x : W.Nears (fun _ => (R b p).1.1) (Sites.family T L b o V.1) X ε) : |r - mass X| ≤ 2 * ε :=
  x.abs_le holds.clears (g.congr fun v => by dsimp only; rw [mass_family, sub_add_cancel])

set_option maxHeartbeats 800000 in
theorem exists_shows (fit : IsFit L T) (start : IsConvex o.1) (low : ∀ v, ∀ t > 0, Y.all.sec ↑(T.deg v - t • h) = ⊥) (s : Finset {Z : Sites.Sub W R j // Z.IsSteady c}) (n : ℕ) (pos : 0 < ε) :
    ∃ U : Set Site, U.Countable ∧ ∀ J : Site ↪ Site, .range J ⊆ Uᶜ → ∃ V : Sites.Sub W R j →o GradedSubmodules (moved (J.trans T.free) L), (∀ Z, torsion J L T ≤ V Z) ∧ ∀ Z ∈ s, Shows ε n (V Z.1) Z.1 c := by
  classical
  obtain ⟨η, η0, lt⟩ := exists_pos_mul_lt pos (s.card + 1)
  choose U count k using fun Z : {Z : Sites.Sub W R j // Z.IsSteady c} => Z.2.exists_true holds pencils ample c low n η0
  have few := s.countable_toSet.biUnion fun Z _ => count Z
  refine ⟨_, few, fun J off => ?_⟩
  choose M kept near using fun Z : s => k Z _ (Set.subset_biUnion_of_mem (u := U) Z.2) few
  let V (Z) : GradedSubmodules (moved (J.trans T.free) L) := subs (M Z) fun _ _ x m => left_trans (Y := Y) x ▸ (kept Z (fresh_left few off m)).2 rfl
  let below (Z) : Finset s := {X | X.1.1 ≤ Z}
  refine ⟨⟨fun Z => torsion J L T ⊔ (below Z).sup V, fun _ _ l => sup_le_sup_left (Finset.sup_mono (Finset.monotone_filter_right _ fun _ _ => l.trans')) _⟩, fun _ => le_sup_left, fun Z m t i => ?_⟩
  have null := nears_torsion (W := W) (R := R) (J := J) (t := t) (c := c) fit start η0
  convert (null.sup (Plane.Nears.sum (s := below Z) fun X _ => near X t i)).mono (δ := ε) (by grw [Finset.card_le_univ, Fintype.card_coe]; linarith) using 1
  · exact family_sup.trans (congrArg _ (Finset.apply_sup_eq_sup_comp (fun V : GradedSubmodules (moved (J.trans T.free) L) => Sites.family T L _ _ V.1) (fun _ _ => family_sup)
      (funext fun _ => Prime.comap_unit_bot)))
  rw [bot_sup_eq]
  exact le_antisymm (Finset.le_sup_of_le (b := ⟨Z, m⟩) (by simp [below]) le_rfl) (Finset.sup_le fun X m => (Finset.mem_filter.1 m).2 ⟨_, many c t⟩)

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
