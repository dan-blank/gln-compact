import GaussianModel.Cohomology.Classes.RingIndependence
import GaussianModel.Cohomology.Classes.CartesianSquares.RegularSequence
import GaussianModel.Ramanujan.Variety.Koszul.RegularQuotient

namespace GaussianCohomology.Divisor
open RamanujanBound Variety Function Finset TensorProduct
open CategoryTheory hiding Mod

variable {k : Type} [Field k] {X Y : Variety k} {f : Map Y X} {R : Type} [Ring R] [Algebra k R] {E K L G : X.Rep R}

theorem like_tensor {V : X.Mod} (e : E.toMod.tensor V ≅ G.toMod) (c : ∀ r m v, e.hom (E.act r m ⊗ₜ v) = G.act r (e.hom (m ⊗ₜ v))) : (E.tensor V).Like G :=
  Rep.like_of_mod (E := E.tensor V) e fun r => Mod.tensor_ext (c r)

theorem like_tensor_twist (E : X.Rep R) (V : X.Mod) (g : X.G) : (E.tensor (V.twist g)).Like ((E.tensor V).twist g) :=
  like_tensor (G := (E.tensor V).twist g) (E.toMod.tensorTwist V g) fun _ _ _ => rfl

theorem like_tensor_line (E : X.Rep R) (g : X.G) : (E.tensor (X.O.twist g)).Like (E.twist g) :=
  like_tensor (G := E.twist g) (E.toMod.tensorLine g) fun r m (a : X.A) => ((E.act r).map_smul a m).symm

theorem like_tensor_pi (E : X.Rep R) {ι : Type} [Fintype ι] [DecidableEq ι] (V : ι → X.Mod) : (E.tensor (.pi V)).Like (.pi fun i => E.tensor (V i)) :=
  like_tensor (G := .pi fun i => E.tensor (V i)) (E.toMod.tensorPi V) fun _ _ _ => rfl

theorem like_tensor_quot [f.Linear] {I : Ideal X.A} [X.O.Homog I] (c : f.Cuts I) (E : X.Rep R) : (E.tensor (X.O.quot I)).Like ((E.pull f).push f) := by
  have : X.Homog I := .of_mod ‹_›
  refine (like_tensor (G := E.modIdeal I) (E.toMod.tensorQuot I) fun r m => Ideal.Quotient.mk_surjective.forall.2 fun a => ?_).trans
    (Rep.like_of_bijective (Variety.Rep.desc (E := E) (F := (E.pull f).push f)
      ⟨f.unit E.toMod, fun r m => (LinearMap.congr_fun (Identify.unit_natural f (E.op r)) m).symm⟩ (c.ker_unit E.toMod).ge)
      ⟨LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot' _ _ (c.ker_unit E.toMod).symm), fun x =>
        let ⟨a, h⟩ := c.unit_surjective E.toMod x; ⟨Submodule.Quotient.mk a, h⟩⟩)
  have e (m : E) : (E.toMod.tensorQuot I).hom (m ⊗ₜ Ideal.Quotient.mk I a) = Submodule.Quotient.mk (a • m) := quotTensorEquivQuotSMul_mk_tmul I a m
  exact (e _).trans ((congrArg ((E.modIdeal I).act r) (e m)).trans (by simp)).symm

theorem short_tensor {U V W : X.Mod} {u : U ⟶ V} {v : V ⟶ W} (s : Tor.Near .univ u v) (a : E.toMod.rightExact.Acyclic .univ W) :
    (E.tensor U).Short (E.tensor V) (E.tensor W) :=
  .of_on (Rep.tensorMap (𝟙 E) u) (Rep.tensorMap (𝟙 E) v) ((injOn_lTensor_iff E).2 (a.near_injOn s))
    (.of_exact (lTensor_exact E s.exact s.surj)) (.of_surjective (LinearMap.lTensor_surjective E s.surj))

theorem acyclic_twist {M V : X.Mod} (g : X.G) (a : M.rightExact.Acyclic .univ V) : M.rightExact.Acyclic .univ (V.twist g) :=
  fun i => (V.twist_tor M g _).disjoint_iff.2 (a i)

variable [X.Projective] [Y.Projective] [f.Linear] [Norm R] [Neumann R]

theorem twist_foldr {ι : Type} [DecidableEq ι] (s : ι → X.Form) (x : ClassSpace X R) {l : List ι} (n : l.Nodup) :
    (-1 : ℝ) ^ l.length • ClassSpace.twist (∑ i ∈ l.toFinset, (s i).deg) ((l.map s).foldr (fun s x => x - ClassSpace.twist (-s.deg) x) x) =
      ∑ T ∈ l.toFinset.powerset, (-1 : ℝ) ^ #T • ClassSpace.twist (∑ i ∈ T, (s i).deg) x := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have out : i ∉ l.toFinset := by simpa using (List.nodup_cons.1 n).1
    have e : ∑ T ∈ l.toFinset.powerset, (-1 : ℝ) ^ #(insert i T) • ClassSpace.twist (∑ i ∈ insert i T, (s i).deg) x =
        -ClassSpace.twist (s i).deg (∑ T ∈ l.toFinset.powerset, (-1 : ℝ) ^ #T • ClassSpace.twist (∑ i ∈ T, (s i).deg) x) := by
      rw [map_sum, ← sum_neg_distrib]
      exact sum_congr rfl fun T m => by simp [notMem_of_mem_powerset_of_notMem m out, pow_succ]
    rw [List.toFinset_cons, sum_powerset_insert out, e, ← ih n.of_cons, sum_insert out]
    simp [pow_succ, smul_sub, ← sub_eq_add_neg, neg_add_eq_sub]

theorem cl_tensor_koszul {n : ℕ} {s : Fin n → X.Form} (r : X.RegularSeq X.A (.ofFn fun i => (s i).val)) (e : E.IsSheaf)
    (a : E.toMod.rightExact.Acyclic .univ ((X.O.modIdeal (.span (.range fun i => (s i).val))).twist (∑ i, (s i).deg))) :
    (-1 : ℝ) ^ n • (E.tensor ((X.O.modIdeal (.span (.range fun i => (s i).val))).twist (∑ i, (s i).deg))).cl =
      ∑ T : Finset (Fin n), (-1 : ℝ) ^ #T • ClassSpace.twist (∑ i ∈ T, (s i).deg) E.cl := by
  have line (g : X.G) := (like_tensor_line E g).symm.isSheaf (e.twist g)
  have pi (p : ℕ) := like_tensor_pi E fun T : {T : Finset (Fin n) // #T = p} => X.O.twist (∑ i ∈ T.1, (s i).deg)
  rw [← sum_fiberwise_of_maps_to (g := card) (t := range (n + 1)) fun T _ => mem_range_succ_iff.2 (card_finset_fin_le T)]
  refine Eq.trans (by simp [pow_succ]) (RegularSeq.koszul_induction (M := X.O) r (P := fun p Q => E.toMod.rightExact.Acyclic .univ Q → (E.tensor Q).IsSheaf ∧
    -(-1 : ℝ) ^ p • (E.tensor Q).cl = ∑ q ∈ range p, ∑ T : Finset (Fin n) with #T = q, (-1 : ℝ) ^ #T • ClassSpace.twist (∑ i ∈ T, (s i).deg) E.cl) ?_ ?_ a).2
  · intro Q _ _
    have z : X.Null (E.tensor Q) := .of_subsingleton
    exact ⟨Rep.isSheaf_of_null z, by simp [ClassSpace.cl_of_null z]⟩
  intro p _ Q Q' u v i x o ih a
  have flat : Module.Flat X.A (X.O.koszul s p) := inferInstanceAs (Module.Flat X.A ({T : Finset (Fin n) // #T = p} → X.A))
  obtain ⟨q, ih⟩ := ih fun j => ((RightExact.acyclic_of_flat flat).shift_iff (S := .univ) ⟨i, x, o⟩ j).1 (a _)
  have t := short_tensor ⟨i, x, o⟩ a
  have q' := t.isSheaf₃ q ((pi p).symm.isSheaf (.pi fun _ => line _))
  have sum : ∑ T : Finset (Fin n) with #T = p, (-1 : ℝ) ^ #T • ClassSpace.twist (∑ i ∈ T, (s i).deg) E.cl = (-1 : ℝ) ^ p • (E.tensor (X.O.koszul s p)).cl := by
    rw [(pi p).cl, ClassSpace.cl_pi fun _ => line _, smul_sum, sum_subtype (p := fun T => #T = p) _ (by simp)]
    exact sum_congr rfl fun T _ => by rw [T.2, ClassSpace.twist_cl, (like_tensor_line E _).cl]
  exact ⟨q', by rw [sum_range_succ, ← ih, sum, t.cl q q']; module⟩

theorem push_pull_regularSeq {l : List X.Form} (c : f.Cuts (.ofList (l.map Form.val))) (r : X.RegularSeq X.A (l.map Form.val)) (x : ClassSpace X R) :
    ClassSpace.push f (ClassSpace.pull f x) = l.foldr (fun s x => x - ClassSpace.twist (-s.deg) x) x := by
  have := c.finiteTor r
  obtain ⟨T, val⟩ : ∃ T : ClassSpace X R →L[ℝ] ClassSpace X R, ∀ x, T x = l.foldr (fun s x => x - ClassSpace.twist (-s.deg) x) x :=
    l.rec ⟨.id _ _, fun _ => rfl⟩ fun s _ ⟨T, e⟩ => ⟨T - ClassSpace.twist (-s.deg) ∘L T, by simp [e]⟩
  obtain ⟨d, syz⟩ := (ClassSpace.eventually_syzygy f 0).exists
  refine congr($(ClassSpace.ext_syzygy (S := ClassSpace.push f ∘L ClassSpace.pull f) (T := T) d fun E e => ?_) x).trans (val x)
  obtain ⟨a, p⟩ := syz R E e
  obtain ⟨n, s, rfl⟩ : ∃ n, ∃ s : Fin n → X.Form, .ofFn s = l := ⟨_, _, List.ofFn_get l⟩
  replace c : f.Cuts (Ideal.span (.range fun i => (s i).val) • (⊤ : Submodule X.A X.O)) := by convert c; simp [Ideal.ofList, Set.range]
  have : X.Homog (Ideal.span (.range fun i => (s i).val) • (⊤ : Submodule X.A X.O)) := .of_mod (X.O.homog_smul _)
  have x := cl_tensor_koszul (s := s) (by rwa [List.map_ofFn] at r) e.isSheaf (acyclic_twist _ fun i => (c.tor_iff E.toMod i).1 (a i))
  have y := twist_foldr s E.cl (List.nodup_finRange n)
  rw [List.toFinset_finRange, powerset_univ, ← x, List.length_finRange, (like_tensor_twist E _ _).cl, ← ClassSpace.twist_cl, ← List.ofFn_eq_map] at y
  rw [ContinuousLinearMap.comp_apply, ClassSpace.pull_cl f e.isSheaf a, ClassSpace.push_cl_of_le f c.irr_le p, val, ← (like_tensor_quot c E).cl]
  simpa only [ClassSpace.twist_twist, neg_add_cancel, ClassSpace.twist_zero] using congrArg (ClassSpace.twist (-∑ i, (s i).deg)) (smul_right_injective _ (by simp) y).symm

theorem push_pull_divisor {s : X.Form} (c : f.Cuts (.span {s.val})) (r : X.RegularSeq X.A [s.val]) (x : ClassSpace X R) :
    ClassSpace.push f (ClassSpace.pull f x) = x - ClassSpace.twist (-s.deg) x := push_pull_regularSeq (l := [s]) (by simpa) r x

end GaussianCohomology.Divisor
