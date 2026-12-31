import GaussianModel.Cohomology.Classes.CartesianSquares.TorIndependence
import GaussianModel.Ramanujan.Variety.GradedModule.ClosedSubscheme

noncomputable section
namespace RamanujanBound.Variety
open CategoryTheory Function TensorProduct Tor RightExact

variable {k : Type} [Field k] {X Y X' : Variety k} {l : List X.Form} {V : X.Mod}

instance homog_ofList_forms (l : List X.Form) : X.Homog (.ofList (l.map Form.val)) :=
  X.homog_span fun _ h => let ⟨s, _, e⟩ := List.mem_map.1 h; ⟨_, e ▸ s.mem⟩

namespace Map
variable {f : Map Y X} {g : Map X' X} {M N : Y.Mod} {u : M ⟶ N} {I : Ideal X.A}

theorem injOn_of_push (H : ∀ (y : Y.Point) d, ∃ a, f.deg a - d ∈ y.cone) (h : X.InjOn .univ (f.pushMap u).hom) : Y.InjOn .univ u.hom :=
  Mod.injOn_of_deg u fun y _ d m hm z => by
    obtain ⟨a, b, hb, n⟩ := H y d
    obtain ⟨s, hs, e⟩ := (f.injOn_pushMap_iff u).1 h (f.pt y) a (b • m) (M.smul_mem' hb hm) (by rw [map_smul, z, smul_zero])
    exact y.killed_of_smul n ⟨_, mt (f.mem_pt s.mem).2 hs, e⟩

theorem injOn_push_of_le (l : X.irr.map f.ring ≤ Y.irr.radical) (h : Y.InjOn .univ u.hom) : X.InjOn .univ (f.pushMap u).hom :=
  (f.injOn_pushMap_iff u).2 fun x _ m _ z => by
    obtain ⟨s, hs, n⟩ := x.exists_form
    obtain ⟨j, e⟩ := Ideal.radical_le_radical_iff.2 (mem_torsion_iff_radical.1 (null_submodule.1 ((Mod.injOn_univ u).1 h) z)) (l (Ideal.mem_map_of_mem _ hs))
    exact ⟨s ^ j, mt (x.isPrime.mem_of_pow_mem j) n, by simpa using e⟩

namespace Cuts

theorem unit_surjective (c : f.Cuts I) (V : X.Mod) : Surjective (f.unit V).hom := fun x =>
  (f.toPull_surjective c.surj V (f.fromPush _ x)).imp fun _ h => f.fromPush_injective _ c.deg.1 ((f.fromPush_pushLift ..).trans h)

theorem ker_unit (c : f.Cuts I) (V : X.Mod) : (f.unit V).hom.ker = I • ⊤ := Submodule.ext fun m => by
  rw [← c.ker, ← f.ker_toPull c.surj, LinearMap.mem_ker, ← map_eq_zero_iff _ (f.fromPush_injective _ c.deg.1), f.fromPush_pushLift]; rfl

variable [X.Homog I]

def pushIso (c : f.Cuts I) : X.O.quot I ≅ f.push Y.O :=
  have e : I = (f.unit X.O).hom.ker := by rw [c.ker_unit]; simp
  Mod.isoOfBijective (Mod.desc (f.unit X.O) I e.le) ⟨LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot' _ _ e),
    fun x => let ⟨a, h⟩ := c.unit_surjective X.O x; ⟨Submodule.Quotient.mk a, h⟩⟩ ≪≫ f.pushCongr f.pullStructureSheafIso

theorem tor_iff (c : f.Cuts I) (V : X.Mod) (i : ℕ) :
    Disjoint .univ (Y.supp (f.tor V (i + 1))) ↔ Disjoint .univ (X.supp ((X.O.quot I).tor V (i + 1))) := by
  rw [(Mod.Like.trans (U := .univ) (V.rightExact.like_tor (S := .univ) (.of_iso c.pushIso) _) (Mod.tor_comm ..)).disjoint_iff,
    ← zero_add i, Map.tor, Mod.tor, tor_iterate, tor_iterate, disjoint_first, disjoint_first]
  generalize syz^[i] V = V
  refine .trans ?_ (f.injOn_tensor_push _ _).symm
  refine .trans (.symm ?_) ⟨injOn_push_of_le c.irr_le, injOn_of_push fun y d => (c.deg.2 d).imp fun _ e => by simp [e]⟩
  exact injOn_congr (a := (TensorProduct.rid Y.A (f.Pull (syz V))).toLinearMap) (b := (TensorProduct.rid Y.A (f.Pull (cover V))).toLinearMap)
    (f' := f.pullLin (toCover V).hom) (.of_bijective (LinearEquiv.bijective _)) (.of_injective (LinearEquiv.injective _)) (ext' (by simp))

theorem finiteTor_of_perfect (c : f.Cuts I) (p : X.Perfect (X.A ⧸ I)) : f.FiniteTor := finiteTor_iff.2 <| p.bounded.imp fun _ h V _ =>
  (c.tor_iff V _).2 (disjoint_tor (V := X.O.quot I) h (Set.mapsTo_univ ..) (by omega))

theorem finiteTor [IsNoetherianRing X.A] (c : f.Cuts (.ofList (l.map Form.val))) (r : X.RegularSeq X.A (l.map Form.val)) : f.FiniteTor := c.finiteTor_of_perfect r.perfect

theorem finiteTor_divisor [IsNoetherianRing X.A] {s : X.Form} (c : f.Cuts (.span {s.val})) (r : X.RegularSeq X.A [s.val]) : f.FiniteTor :=
  finiteTor (l := [s]) (by simpa) r

end Cuts
end Map
end RamanujanBound.Variety
