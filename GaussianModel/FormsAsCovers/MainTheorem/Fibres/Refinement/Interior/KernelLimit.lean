import GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Interior.SubmoduleLimit
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.MatrixOfMap

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand Grand.Variety Filter Topology Products Products.Rough Prime.Yoneda Matrix
open Grand.Limit (Divisors IsConvex)
open Language.Thick (coh)
open Prime.Split (len_sq rank_sq)
open scoped NNReal

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {F Ω C : Type} [OpField F] [OpField Ω] [OpField C]
  {E : Y.Sheaf H} {M : Y.Mod H} {L : Model.Over.Flat fun _ => E.M} {L' : Model.Over.Flat fun _ => M} [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {φ : F →ₒ Ω}
  {W : Plane S φ T.reserved} {G : Prime.Ground} {D : G.Tame tripleUltrafilter} {N : Sites T D} {k : Deg H → ℕ} {a o : Deg H} {R : ∀ a : Deg H, IsConvex a.1 → N.Row L (a + o) (k a)}
  {j : C →+* Up W.E} {J : Site ↪ Site} {U : GradedSubmodules E.M} {f : E.M ⟶ M} {l : ℕ} {ε : ℝ}

open Model.Over hiding Flat

variable (t : IsTaut E.M) (t' : IsTaut M)
include t t'

omit [Serves Y.C F] in
theorem ker_across (e : (f.app a).hom.ker = U.1 a) : (across L L' f a).ker ≤ (lift L J U).1 a := fun x m => by
  have := t.space; have := t'.space
  obtain ⟨⟨g, k⟩, x, rfl⟩ := And.intro (Prime.Ends.exists_quasi (f.app a).hom) (L.lim_surjective x)
  obtain ⟨G, lim⟩ := exists_across L' L fun _ => g
  refine ⟨x - fun q => g (f.app a (x q)), fun q => e.le (((f.app a).hom.map_sub ..).trans (sub_eq_zero.2 (k _).symm)), ?_⟩
  rw [map_sub, ← lim, ← across_lim L L', LinearMap.mem_ker.1 m, map_zero, sub_zero]

variable {p : IsConvex a.1} {B : T.Frame L' N.order (a + o) l} {Z} (mat : NearSectionPair.IsMatrix f (R a p).1.1 B Z)
include mat

omit t t' mat in
variable (W) in
abbrev onFrames {k} (Z : Matrix (Fin l) (Fin k) (Up F)) : Matrix (Σ _ : Unit, Fin l) (Σ _ : Unit, Fin k) (Up W.E) := .of fun r c => Prime.Yoneda.up W.j (Z r.2 c.2)

omit t t' mat in
variable (W R f p B Z) in
def IsCarried (V : Sites.Space W k a) : Prop := ∃ 𝒵, W.Matches (fun _ : Unit => (R a p).1.1) 𝒵 V ∧
  W.Matches (fun _ : Unit => B) (fun v => (𝒵 v).map (.piMap fun _ => across L L' f _)) (V.map (Mx.lin (onFrames W Z)))

theorem isCarried (x : W.Vectors E.M fun _ : Unit => a + o) (plain : ∀ i g, T.IsPlain (x.e i g)) : IsCarried W R f p B Z (Mx.img (x.val fun _ => (R a p).1.1)) := by
  obtain ⟨γ, β, e, y, mem⟩ := x
  dsimp only at plain
  obtain ⟨ξ, good, eq⟩ : ∃ (ξ : _ → _ → _) (good : ∀ i g, NearSectionPair.IsGood S (ξ i g)), ∀ i g, T.plain (good i g) = e i g := by choose ξ a b using plain; exact ⟨ξ, a, b⟩
  obtain rfl : e = fun i g => T.plain (good i g) := funext₂ fun i g => (eq i g).symm
  obtain ⟨u, u0, wide⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun r => eventually_all.2 (mem r))).exists
  refine ⟨_, Plane.Vectors.matches _ _ u0 wide, fun ε pos => ?_⟩
  obtain ⟨q, close, near⟩ := Plane.Vectors.matches (W := W) (fun _ : Unit => B) ⟨γ, β, fun i g => T.plain ((good i g).map f t'), y, mem⟩ u0 wide ε pos
  refine ⟨q, ?_, near.mono fun _ k => (k.and (eventually_ge_atTop 0)).mono fun v ⟨k, v0⟩ => ?_⟩
  · rw [← Mx.img_mul]; convert close using 2; ext r c
    simp only [Plane.Vectors.val, of_apply, mul_apply, Fintype.sum_sigma, Fintype.sum_unique, Finset.mul_sum, ← mat.out ((good _ _).carries t t'), mulVec, dotProduct, map_sum,
      map_mul (Prime.Yoneda.up W.j), Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  dsimp only; rw [← LinearMap.range_comp]; convert k using 2
  refine LinearMap.ext fun x => funext fun i => ?_
  rw [LinearMap.comp_apply, LinearMap.coe_piMap, Pi.map_apply, Plane.Vectors.lin_apply, Plane.Vectors.lin_apply]
  simp only [map_sum, W.Ψ_apply _ _ v0, NearSectionPair.π_plain]
  exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun _ _ => (NearSectionPair.π_across L L' f T (good i g) t' t (W.κ_mem v0 _)).symm

theorem exists_isCarried (holds : Sites.Holds W R j) {V} (bounded : Sites.IsBounded W R j p V) (pos : 0 < ε) : ∃ V', IsCarried W R f p B Z V' ∧ Prime.Yoneda.Close ε V V' := by
  classical
  obtain ⟨fix, β, _, x, rfl⟩ := bounded
  obtain ⟨δ, δ0, lt⟩ := exists_pos_mul_lt pos (Fintype.card β * k a)
  choose v b z plain eq unit near using fun c => holds.bounds.exists_vector (fun _ : Unit => (R a p).1.1) (fun _ => (R a p).generates) (x := (x · c))
    (fun _ => fix (j <| x · c) ⟨Pi.single c 1, by ext; simp⟩) δ0
  have key (s : Finset β) : ∃ V, IsCarried W R f p B Z V ∧ Prime.Yoneda.Close (s.card * (k a * δ)) (⨆ c ∈ s, Mx.img (replicateCol Unit (j <| x · c))) V := by
    induction s using Finset.induction with
    | empty => exact ⟨⊥, ⟨_, .bot, by simpa using Plane.Matches.bot⟩, by simp [Prime.Yoneda.Close, xs]⟩
    | insert c s n ih =>
      obtain ⟨⟨V, ⟨𝒵, m, m'⟩, close⟩, 𝒴, e, e'⟩ := And.intro ih (eq c ▸ isCarried t t' mat (v c) (plain c))
      simp only [Finset.iSup_insert, Finset.card_insert_of_notMem n, Nat.cast_succ, add_comm _ (1 : ℝ), one_add_mul]
      refine ⟨_, ⟨_, e.sup m, by simpa only [Submodule.map_sup] using e'.sup m'⟩, .sup ?_ close⟩
      obtain ⟨u, e⟩ := (unit c).map j
      convert (Prime.close_columns (fun r => j (x r c * b c)) (j ∘ z c)).mono (s := k a * δ) ((Finset.sum_le_card_nsmul _ _ δ fun r _ => by
        simpa only [Function.comp, ← map_sub, norm_hom] using near c r).trans (by simp)) using 1
      refine le_antisymm ?_ ?_ <;> rintro _ ⟨w, rfl⟩
      exacts [⟨fun _ => u⁻¹ * w (), by ext; simp [mulVec, dotProduct, ← e, mul_assoc]⟩, ⟨fun _ => u * w (), by ext; simp [mulVec, dotProduct, e, mul_assoc]⟩]
  specialize key .univ
  simp only [Finset.mem_univ, iSup_pos, Finset.card_univ, ← mul_assoc] at key
  exact key.imp fun _ => .imp_right fun k => Prime.img_columns (x.map j) ▸ k.mono lt.le

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
