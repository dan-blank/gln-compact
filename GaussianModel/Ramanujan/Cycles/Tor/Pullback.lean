import GaussianModel.Ramanujan.Cycles.ChernClass
import GaussianModel.Ramanujan.Variety.Constructions
import GaussianModel.Ramanujan.Variety.Smooth.RegularAlong
import GaussianModel.Ramanujan.Cycles.Tor.AcyclicResolutionKey

noncomputable section
namespace RamanujanBound.Variety
open Function CategoryTheory Test Filter RightExact
variable {k k' k'' : Type} [Field k] [Field k'] [Field k''] {X : Variety k} {Y : Variety k'} {W : Variety k''} {Γ M : Type} [Group Γ]
  [AddCommGroup M] [Module ℂ M] {C : X.Covering Γ} {D : Y.Covering Γ} {E : W.Covering Γ} {ρ : Representation ℂ Γ M} {c : X.Point → M} {V : X.Mod}
  {K : X.Chain}

theorem Map.acyclic_id (U : Set X.Point) (V : X.Mod) : (Map.id X).Acyclic U V := by
  refine acyclic_of_injOn (fun V W u i => .of_injective ?_) V
  have c : (pullId W).hom.hom ∘ₗ (Map.id X).pullLin u.hom = u.hom ∘ₗ (pullId V).hom.hom :=
    Pull.ext _ fun m => (pullId_toPull W (u m)).trans (congrArg u.hom (pullId_toPull V m).symm)
  have : Injective (u.hom ∘ₗ (pullId V).hom.hom) := i.comp (Mod.equiv (pullId V)).injective
  rw [← c, LinearMap.coe_comp] at this
  exact this.of_comp

namespace Covering

theorem Smooth.projDimLE [X.Projective] [h : C.Smooth] (V : X.Mod) : X.ProjDimLE C.Z V X.dim := h.out.regular.projDimLE V

theorem _root_.RamanujanBound.Variety.Mod.IsCoherentSupportedIn.null_of_disjoint (h : V.IsCoherentSupportedIn (C.dom ρ c)) (d : Disjoint C.Z (X.supp V)) : X.Null V :=
  V.null_iff.2 (d.eq_bot_of_ge fun _ m => (h.supp m).1)

variable [IsNoetherianRing X.A]

theorem altSum_linear {H : ℕ → X.Mod} {c' c'' : X.Point → M} (a b : ℂ) (h : FinOn (C.dom ρ c) H) (h' : FinOn (C.dom ρ c') H)
    (e : ∀ n, ∀ x ∈ X.supp (H n), c'' x = a • c x + b • c' x) : altSum (C.of ρ c'') H = a • altSum (C.of ρ c) H + b • altSum (C.of ρ c') H := by
  obtain ⟨N, z⟩ := eventually_atTop.1 h.null
  have s (c) := altSum_eq_sum (l := C.of ρ c) fun n le => of_null (z n le)
  simp only [s, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ => by rw [isRule_of.linear a b (h.each n) (h'.each n) (e n), smul_add, smul_comm a, smul_comm b]

theorem isRule_altSum [IsNoetherianRing Y.A] {Γ' N : Type} [Group Γ'] [AddCommGroup N] [Module ℂ N] {D : Y.Covering Γ'} {τ : Representation ℂ Γ' N}
    (T : X.RightExact Y) (φ : (X.Point → M) → Y.Point → N) (fin : ∀ c (V : X.Mod), V.IsCoherentSupportedIn (C.dom ρ c) → FinOn (D.dom τ (φ c)) (T.tor V))
    (lin : ∀ c c' c'' (a b : ℂ) y, c'' (T.pt y) = a • c (T.pt y) + b • c' (T.pt y) → φ c'' y = a • φ c y + b • φ c' y) :
    C.IsRule ρ fun c V => altSum (D.of τ (φ c)) (T.tor V) where
  additive c := ⟨fun n => altSum_eq_zero fun i => of_null (null_of_null n i), fun u v o i e s =>
    altSum_tor_add (u := u) (v := v) ⟨i, e, s⟩ (isAdditive_of ..) (fin c _ (o.of_injective u i)) (fin c _ (o.of_surjective v s))⟩
  linear a b h h' e := altSum_linear a b (fin _ _ h) (fin _ _ h') fun n _ m => lin _ _ _ _ _ _ (e _ (T.supp_tor _ n m))

end Covering

namespace Covering.Hom

def pull (f : D.Hom C) : C.Test ρ →ₗ[ℂ] D.Test ρ := Test.extend fun c V => altSum (D.of ρ (c ∘ f.pt)) (f.tor V)

theorem preimage_dom (f : D.Hom C) : f.pt ⁻¹' C.dom ρ c ⊆ D.dom ρ (c ∘ f.pt) := fun _ h =>
  ⟨f.mem_Z.2 h.1, fun _ l => f.move_eq (f.mem_Z.2 h.1) l ▸ h.2 _ (f.pt_mono l)⟩

variable [X.Projective] [Y.Projective] [W.Projective] [C.Smooth] (f : D.Hom C) (t : C.Test ρ)

theorem finOn_tor (h : V.IsCoherentSupportedIn (C.dom ρ c)) : FinOn (D.dom ρ (c ∘ f.pt)) (f.tor V) :=
  (f.toMap.finOn_tor h fun x m => Smooth.projDimLE V x m.1).mono f.preimage_dom

omit [C.Smooth] in
theorem pull_of_finite (b : ∀ V : X.Mod, V.IsCoherentSupportedIn C.Z → ∀ᶠ i in Filter.atTop, Y.Null (f.tor V i)) (h : V.IsCoherentSupportedIn (C.dom ρ c)) :
    f.pull (C.of ρ c V) = altSum (D.of ρ (c ∘ f.pt)) (f.tor V) :=
  (isRule_altSum f.rightExact (· ∘ f.pt) (fun _ V o => ⟨fun i => (f.on_tor o i).mono f.preimage_dom, b V (o.mono fun _ m => m.1)⟩)
    fun _ _ _ _ _ _ => id).extend_of h

theorem pull_of (h : V.IsCoherentSupportedIn (C.dom ρ c)) : f.pull (C.of ρ c V) = altSum (D.of ρ (c ∘ f.pt)) (f.tor V) :=
  f.pull_of_finite (fun V o => (f.toMap.finOn_tor o (Smooth.projDimLE V)).null) h

theorem pull_of_eq_sum (h : V.IsCoherentSupportedIn (C.dom ρ c)) :
    f.pull (C.of ρ c V) = ∑ i ∈ .range (X.dim + 1), (-1 : ℤ) ^ i • D.of ρ (c ∘ f.pt) (f.tor V i) :=
  (f.pull_of h).trans (altSum_eq_sum fun _ l => of_null (null_tor (fun _ m => (h.supp m).1) (Smooth.projDimLE V) l))

theorem pull_of_acyclic (h : V.IsCoherentSupportedIn (C.dom ρ c)) (a : f.Acyclic D.Z V) : f.pull (C.of ρ c V) = D.of ρ (c ∘ f.pt) (f.toMap.pull V) :=
  (f.pull_of h).trans (altSum_eq_first fun n => of_null (((f.finOn_tor h).each _).null_of_disjoint (a n)))

theorem pull_sub_mem_below {j : ℕ} (h : V.IsCoherentSupportedIn (C.dom ρ c)) (a : f.Acyclic {y | f.pt y ∈ X.supp V ∧ j ≤ y.dim} V) :
    f.pull (C.of ρ c V) - D.of ρ (c ∘ f.pt) (f.toMap.pull V) ∈ D.below ρ j := by
  rw [f.pull_of_eq_sum h, Finset.sum_range_succ', pow_zero, one_smul, show f.tor V 0 = f.toMap.pull V from rfl, add_sub_cancel_right]
  exact sum_mem fun i _ => zsmul_mem (of_mem_below ((f.finOn_tor h).each _) fun y m => not_le.1 fun l =>
    Set.disjoint_left.1 (a i) ⟨f.rightExact.supp_tor V _ m, l⟩ m) _

theorem pull_altSum_tor {H : ℕ → X.Mod} (h : FinOn (C.dom ρ c) H) :
    f.pull (altSum (C.of ρ c) H) = altSum (fun V => altSum (D.of ρ (c ∘ f.pt)) (f.tor V)) H :=
  (map_altSum f.pull (h.zero (isAdditive_of ..))).trans (altSum_congr fun n => f.pull_of (h.each n))

theorem pull_id : (Hom.id C).pull t = t := by
  refine (LinearMap.congr_fun (Test.hom_ext (ψ := .id) fun c V _ o => ?_) t).trans (LinearMap.id_apply t)
  have e : c ∘ (Hom.id C).pt = c := funext fun x => congrArg c (Map.pt_id x)
  rw [pull_of_acyclic (Hom.id C) o (Map.acyclic_id _ V), e, LinearMap.id_apply]
  exact ((Mod.Like.of_iso (Map.pullId V).symm).apply_eq (isAdditive_of C ρ c) o).symm

theorem pull_comp [D.Smooth] (g : E.Hom D) : (f.comp g).pull t = g.pull (f.pull t) := by
  refine LinearMap.congr_fun (g := g.pull ∘ₗ f.pull) (Test.hom_ext fun c V _ o => ?_) t
  have h := f.finOn_tor o
  rw [LinearMap.comp_apply, pull_of _ o, pull_of _ o, g.pull_altSum_tor h,
    show c ∘ (f.comp g).pt = (c ∘ f.pt) ∘ g.pt from funext fun x => congrArg c (f.pt_comp g.toMap x)]
  exact f.altSum_tor_comp g.toMap h.null (fun n => g.finOn_tor (h.each n)) (isAdditive_of ..)

theorem pull_twist (g : X.G) : f.pull (twist g t) = twist (f.deg g) (f.pull t) := by
  refine LinearMap.congr_fun (f := f.pull ∘ₗ twist g) (g := twist (f.deg g) ∘ₗ f.pull) (Test.hom_ext fun c V _ o => ?_) t
  rw [LinearMap.comp_apply, LinearMap.comp_apply, twist_of o, pull_of _ o, pull_of _ (o.twist g),
    map_altSum _ ((f.finOn_tor o).zero (isAdditive_of ..))]
  exact altSum_congr fun n => ((f.like_tor_twist V g n).apply_eq (isAdditive_of ..) ((f.finOn_tor (o.twist g)).each n)).trans
    (twist_of ((f.finOn_tor o).each n) _).symm

theorem pull_chern {Y : Variety k} [Y.Projective] {D : Y.Covering Γ} (f : D.Hom C) (t : C.Test ρ) (g : X.G) :
    f.pull (chern g t) = chern (f.deg g) (f.pull t) := map_chern _ (f.pull_twist · g) t

theorem pull_of_eq_zero (h : V.IsCoherentSupportedIn (C.dom ρ c)) (n : ∀ y, f.pt y ∉ X.supp V) : f.pull (C.of ρ c V) = 0 :=
  (f.pull_of h).trans (altSum_eq_zero fun i => of_null ((f.on_tor h.self i).mono (T := ∅) n).null)

end Covering.Hom
end RamanujanBound.Variety
