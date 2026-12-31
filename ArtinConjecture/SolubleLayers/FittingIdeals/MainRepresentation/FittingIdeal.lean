import ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.Hypotheses
import ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.RestrictionInjective

namespace ArtinSoluble.R.Main

open TensorProduct LinearMap IsLocalRing RelFitting Lift Topology

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A : Type} [CommRing A] {𝔫 : Ideal A} {n m : ℕ} {lam : ℤ_[p]ˣ}
  {C : Complexes (D.frame n lam) 𝔫} {V : MatRep D.GK (ZMod p) A} {t : Bool} {L L' : D.Adm n}
  {E E' : Type} [AddCommGroup E] [Module A E] [AddCommGroup E'] [Module A E']

theorem unipotent {B L : D.Layer} (l : L ≤ B) (ρ : Representation A D.GK E) (hp : ∀ x : E, p • x = 0)
    (hfix : ∀ g ∈ L.sub, ∀ x, ρ g x = x) : Unipotent ρ B.sub := by
  intro T S hT hS step w hw
  let _ : Module (ZMod p) T := AddCommGroup.zmodModule fun x => Subtype.ext (hp x.1)
  let ρ' : Representation A B.sub T := (ρ.subrepresentation T fun g w hw => hT g w hw).comp B.sub.subtype
  have : Finite (D.GK ⧸ L.sub) := inferInstanceAs (Finite L.Gal)
  have : L.sub.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨k, hk⟩ := (Setting.Layer.isGalPExt l).pow_mem
  exact Local.unipotent_induction (Local.toZModRepresentation p ρ') (L.sub.subgroupOf B.sub) (fun g => ⟨k, hk _ g.2⟩)
    ((S.comap T.subtype).toAddSubgroup.toZModSubmodule p) (fun g w hw => hS g w hw)
    (fun w _ h => step w w.2 fun g hg => h ⟨g, hg⟩) (w := ⟨w, hw⟩) fun g hg => Subtype.ext (hfix g hg w)

variable (C t E) in
theorem ex0 : Sys.Exact ((C.inc t).tensor E).f0 ((C.loc t).tensor E).f0 :=
  exact_tensor (C.exact0 t) (C.goodY t).g0.flat E

variable (C t E) in
theorem ex1 : Sys.Exact ((C.inc t).tensor E).f1 ((C.loc t).tensor E).f1 :=
  exact_tensor (C.exact1 t) (C.goodY t).g1.flat E

namespace Input

variable (I : Input C.toPair V) (M : (C.S t).Matrix L) (k : Kills (𝔫 ^ (m + 1)) E) {x : Fin M.n1 → E}
  {f : Place p → ZMod p → E}

def Has (L' : D.Adm n) (x : Fin M.n1 → E) (f : Place p → ZMod p → E) : Prop :=
  (I.val t k).Rel ((C.inc t).tensor E) (L := L) L' (M.cyc x) f

variable {I M k}

theorem Has.map (h : I.Has M k L' x f) (k' : Kills (𝔫 ^ (m + 1)) E') (φ : E →ₗ[A] E') :
    I.Has M k' L' (φ ∘ x) fun v => φ ∘ f v := by
  obtain ⟨l, a, ha, hf⟩ := h
  refine ⟨l, φ.lTensor _ a, ?_, fun v hv => ?_⟩
  · dsimp only at ha ⊢
    rw [← M.lTensor_cyc, rl, ha, rl, rl]
  · beta_reduce
    rw [hf v hv, ← I.val_nat t k k' φ (Values.d0_loc (ex1 C t E) ha) hv]
    exact congrArg (fun y => (I.val t k').r L' y v) (rl _ φ a).symm

theorem Has.unique {L'' f'} (h : I.Has M k L' x f) (h' : I.Has M k L'' x f') {v v'} (hv : v ∈ (D.side t).ConjugatePlaces)
    (hv' : v' ∈ (D.side t).ConjugatePlaces) : f v - f v' = f' v - f' v' :=
  Values.Rel.unique (ex0 C t E) (ex1 C t E) h h' (s := 0) (by rw [map_zero, add_zero]) hv hv'

variable [IsLocalRing A] (hne : 𝔫 ≠ ⊤) (hnil : maximalIdeal A ≤ 𝔫.radical) (hp : (p : A) ∈ 𝔫)
include hne hnil hp

variable (I M)
include I

end Input

end ArtinSoluble.R.Main
